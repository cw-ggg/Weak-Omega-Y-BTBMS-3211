import StarSplit
import R4ValidityGenerated

/-! 普通 BTBMS 上的闭式森林、生成地址及全部第一代。 -/
set_option autoImplicit false
namespace R5TriProbe
open TBMS.Native TBMSY.BTBMS.NER KCheck.UnderK.Second R4Validity
open LetterHeight (pile ready)

/-- 物理父号从零起算。 -/
def pairs (k : ℕ) : List (List (ℕ × BTBMS.Forest)) :=
  List.replicate k [(1,.empty),(1,.empty)]

def L (k : ℕ) : BTBMS.Forest := .node [[],[(0,.node (pairs k ++ [[(1,.empty)]]))]]

def A (k m : ℕ) : BTBMS.Forest := .node [[],List.replicate m (0,.node (pairs k))]

/-- 下标串从种子之后开始。 -/
def suffix (k : ℕ) : List ℕ := 1 :: (List.replicate k 0 ++ (1 :: List.replicate (k+1) 0))

def address (k : ℕ) : List ℕ := [2,1,1,k] ++ suffix k

/-- 逐个调用普通 BTBMS 的默认展开。 -/
def follow (x : BTBMS.Forest) (p : List ℕ) : Option BTBMS.Forest :=
  p.foldr (fun i next z => (BTBMS.expand z i).bind next) some x

theorem follow_cons (x : BTBMS.Forest) (i : ℕ) (p : List ℕ) :
    follow x (i :: p) = (BTBMS.expand x i).bind (fun y => follow y p) := rfl

theorem length (k : ℕ) : (address k).length = 2*k+7 := by
  simp [address,suffix]; omega

theorem code_L (k : ℕ) : enc (L k) = ready k := by
  simp only [L,pairs,enc_node,col,cell,List.map_cons,List.map_nil,List.map_append,
    List.map_replicate,enc_empty,Expr.ofColumns,List.foldl_append]
  rfl

theorem code_A (k m : ℕ) : enc (A k m) =
    one.snoc (TBMS.Floor.refine .nil 1 (List.replicate m (pile 1 k))) := by
  rw [A,enc_node,List.map_cons,List.map_cons,List.map_nil]
  change one.snoc (col (List.replicate m (0,.node (pairs k)))) = _
  apply congrArg (Expr.snoc one)
  apply Raw.column_eq
  rw [R4Validity.entries,TBMS.Floor.refine_entries,List.map_replicate,List.map_replicate]
  simp only [cell,enc_node,pairs,List.map_replicate,col,List.map_cons,List.map_nil,enc_empty]
  rfl

/-- 两次普通复制，分别跟随 k 和 k+1 次逐列删除。 -/
theorem raw_suffix (k : ℕ) : Raw.walk (WeakE.Fn k) (suffix k) = some (ready k) := by
  apply Trim.start (by simp [wrap]) (LetterHeight.from_star k)
  apply appendWalk (LetterHeight.cut_shell k)
  exact Trim.start (by simp [LetterHeight.shell,wrap]) (LetterHeight.via_zero k)
    (LetterHeight.cut_extra k)

theorem raw_address (k : ℕ) : Raw.walk (Raw.limitChild 3) (address k) = some (enc (L k)) := by
  rw [code_L]
  exact appendWalk (WeakE.pathFn k) (raw_suffix k)

/-- 同时转移每一步的下标和标准性。 -/
theorem decode {x y : BTBMS.Forest} {p : List ℕ} (s : BTBMS.IsStd x)
    (h : Raw.walk (enc x) p = some (enc y)) : follow x p = some y ∧ BTBMS.IsStd y := by
  induction p generalizing x with
  | nil =>
    have e : x = y := enc_injective (Option.some.inj h)
    subst x
    exact ⟨rfl,s⟩
  | cons i p ih =>
    rw [Raw.walk] at h
    split at h
    · contradiction
    rw [fs_eq (BTBMS.Closure.std_inL s)] at h
    obtain ⟨u,t,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,f,rfl⟩ := Option.map_eq_some_iff.mp t
    rw [follow_cons,f,Option.bind_some]
    exact ih (.expand i s f) r

theorem generated (k : ℕ) : follow (BTBMS.seed 3) (address k) = some (L k) ∧ BTBMS.IsStd (L k) :=
  decode (.seed 3) (by rw [enc_seed]; exact raw_address k)

/-- 末列单裸且指直属主，特殊步的头数为 n+1。 -/
theorem first (k n : ℕ) : BTBMS.expand (L k) n = some (A k (n+1)) := by
  have h := fs_eq (BTBMS.Closure.std_inL (generated k).2) n
  rw [code_L] at h
  have a : Raw.fs (ready k) n = some (enc (A k (n+1))) := by
    rw [code_A]
    exact LetterHeight.special one .nil 0 (pile 1 k) (n+1) (Nat.succ_pos _)
  obtain ⟨x,e,c⟩ := Option.map_eq_some_iff.mp (h.symm.trans a)
  exact e.trans (congrArg some (enc_injective c))

theorem child_address (k n : ℕ) :
    follow (BTBMS.seed 3) (address k ++ [n]) = some (A k (n+1)) := by
  have append (p : List ℕ) (x : BTBMS.Forest) :
      follow x (p ++ [n]) = (follow x p).bind (fun y => BTBMS.expand y n) := by
    induction p generalizing x with
    | nil =>
      change (BTBMS.expand x n).bind some = BTBMS.expand x n
      cases BTBMS.expand x n <;> rfl
    | cons i p ih =>
      rw [List.cons_append,follow_cons,follow_cons,Option.bind_assoc]
      simp only [ih]
  rw [append,(generated k).1,Option.bind_some,first]

theorem children (k n : ℕ) : BTBMS.IsStd (A k (n+1)) ∧ A k (n+1) < L k := by
  have s := (generated k).2
  have v := BTBMS.Closure.std_inL s
  exact ⟨.expand n s (first k n),BTBMS.Closure.expand_lt (by simp [L,BTBMS.Tree.empty])
    v.1 v.2.1 (first k n)⟩

theorem lt_next (k : ℕ) : L k < A (k+1) 1 := by
  apply (R4Validity.lt_iff _ _).mp
  rw [code_L,code_A,LetterHeight.pile_succ]
  change ExprLt (wrap ((pile 1 k).snoc (bare 2))) (wrap ((pile 1 k).snoc (two 2 2)))
  apply lt_after_prefix one []
  have e : ExprLt ((pile 1 k).snoc (bare 2)) ((pile 1 k).snoc (two 2 2)) :=
    lt_after_prefix (pile 1 k) [] (by decide +kernel)
  change (match TBMS.Native.cmp _ _ with | .eq => Ordering.eq | d => d) = .lt
  unfold ExprLt at e
  rw [e]

end R5TriProbe
