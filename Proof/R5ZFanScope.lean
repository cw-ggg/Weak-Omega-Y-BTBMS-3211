import R5ZFanDouble

/-! 由原生栈证明，根孩子以后，所有深度均不再使用根与孩子之间的号码。 -/
set_option maxHeartbeats 1400000
namespace R5ZFan
open TBMSY.BTBMS.NER.Raw.Scope
open BTBMS (Tree Forest Column shiftVal)
open BTBMS.Scan
open R5WReselectReview (Cut)
open R4Validity (enc col cell)
variable {x : Cut} {i j : ℕ} {c : Column}

def rebase (i : ℕ) (f : Forest) : Forest := Tree.map (fun p => p - (i-1)) f

def Child (c : Column) : Prop := ∃ h t, c = (0,h) :: t

theorem head_child (h : Child c) : headP (col c) = 1 := by
  obtain ⟨a,t,rfl⟩ := h
  rw [headP,R4Validity.entries];rfl

private theorem map_col {A : Stack} {k : ℕ} {f : ℕ → ℕ}
    (ok : CheckCol A k j (col c))
    (fix : ∀ p, (i ≤ p+1 ∨ p = 0) → f p = p)
    (valid : ∀ p, A p → p ≤ headP (col c) → i ≤ p ∨ p ≤ 1)
    (ih : ∀ e ∈ c, OK (nextA A j (headP (col c))) j j (enc e.2) → Tree.map f e.2 = e.2) :
    Tree.mapCol f c = c := by
  rw [treeMapCol_eq_map]
  conv => rhs; rw [← List.map_id c]
  apply List.map_congr_left
  intro e m
  have g := ok.2 (cell e) (by rw [R4Validity.entries];exact List.mem_map_of_mem m)
  obtain ⟨_,_,b,t,d⟩ := g
  have r : i ≤ e.1+1 ∨ e.1+1 ≤ 1 := valid _ t b
  exact Prod.ext (fix e.1 (by omega)) (ih e m d)

private theorem map_inside {f : ℕ → ℕ} (fix : ∀ p, (i ≤ p+1 ∨ p = 0) → f p = p)
    {E : Forest} {A : Stack} {k j : ℕ} (l : i ≤ j+1) (valid : ∀ p, A p → i ≤ p ∨ p ≤ 1)
    (ok : OK A k j (enc E)) : Tree.map f E = E := by
  induction E using (measure (fun b : Forest => sizeOf b)).wf.induction generalizing A k j with
  | h E ih =>
    obtain ⟨cs⟩ := E
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [R4Validity.enc_node,List.map_cons,ok_cons] at ok
      have v : ∀ p, nextA A (j+1) (headP (col c)) p → i ≤ p ∨ p ≤ 1 := by
        intro p t
        exact t.elim (fun e => .inl (l.trans_eq e.symm)) (fun u => valid _ u.2)
      have u : Tree.mapCol f c = c := by
        apply map_col ok.1 fix (fun p t _ => valid p t)
        intro e m d
        apply ih e.2 _ (l.trans (Nat.le_succ _)) v d
        have z := List.sizeOf_lt_of_mem m
        change sizeOf e.2 < sizeOf (Tree.node (c :: cs))
        cases e;simp at z ⊢;omega
      have t := ih (.node cs) (by change sizeOf (Tree.node cs) < sizeOf (Tree.node (c :: cs));simp) (l.trans (Nat.le_succ _)) v
        (show OK _ k _ (enc (.node cs)) from by rw [R4Validity.enc_node];exact ok.2)
      rw [Tree.map,Tree.node.injEq] at t
      rw [Tree.map,Tree.mapCols,t,u]

/-- 这里 `before.length` 是零基的块首位置。整块以后所有名字都避开中间号。 -/
theorem root_map {before after : List Column} (e : x.val.val.cols = before ++ c :: after)
    (h : Child c) {f : ℕ → ℕ} (k : ∀ p, before.length ≤ p ∨ p = 0 → f p = p) :
    Tree.map f (.node (c :: after)) = .node (c :: after) := by
  have d : R5PointAnchor.code x = (enc (.node before)).append (enc (.node (c :: after))) := by
    apply cols_inj
    rw [R5PointAnchor.code,R4Validity.columns,e,List.map_append,TBMS.Native.Expr.columns_append,
      R4Validity.columns,R4Validity.columns];rfl
  have ok := generated_ok (R5PointAnchor.gen x)
  rw [d,Legal,ok_app] at ok
  have s := ok.2
  rw [R4Validity.columns,Tree.cols,List.length_map,Nat.zero_add,R4Validity.enc_node (c :: after),
    List.map_cons,ok_cons] at s
  have fix : ∀ p, before.length+1 ≤ p+1 ∨ p = 0 → f p = p := fun p u => k p (by omega)
  have v (A : Stack) : ∀ p, nextA A (before.length+1) (headP (col c)) p → before.length+1 ≤ p ∨ p ≤ 1 := by
    intro p t
    rw [head_child h] at t
    exact t.elim (fun u => .inl u.ge) (fun u => .inr u.1)
  have u : Tree.mapCol f c = c := by
    apply map_col s.1 fix (fun p _ b => .inr (b.trans_eq (head_child h)))
    intro a _ g
    exact map_inside fix (Nat.le_succ _) (v _) g
  have l := map_inside fix (Nat.le_succ _) (v _) (show OK _ 0 _ (enc (.node after)) from by
    rw [R4Validity.enc_node];exact s.2)
  rw [Tree.map,Tree.node.injEq] at l
  rw [Tree.map,Tree.mapCols,l,u]

def ChildAt (E : Forest) (i : ℕ) : Prop := ∃ c : Column, E.cols[i]? = some c ∧ Child c

def tailAt (E : Forest) (i : ℕ) := Tree.node (E.cols.drop i)
def normalTail (E : Forest) (i : ℕ) := rebase i (tailAt E i)

theorem ChildAt.restore (h : ChildAt x.val.val i) :
    shift 1 (i-1) (normalTail x.val.val i) = tailAt x.val.val i := by
  obtain ⟨c,e,k⟩ := h
  obtain ⟨l,g⟩ := List.getElem?_eq_some_iff.mp e
  have s : x.val.val.cols = x.val.val.cols.take i ++ c :: x.val.val.cols.drop (i+1) := by
    rw [← g,← List.drop_eq_getElem_cons l,List.take_append_drop]
  rw [normalTail,tailAt,rebase,shift,treeMap_map,List.drop_eq_getElem_cons l,g]
  apply root_map s k
  intro p u
  rw [List.length_take,min_eq_left l.le] at u
  simp only [Function.comp_apply,shiftVal];split <;> omega

theorem ChildAt.shifted (h : ChildAt x.val.val i) (l : 0 < i) (u : i ≤ j) :
    shift i (j-i) (tailAt x.val.val i) = shift 1 (j-1) (normalTail x.val.val i) := by
  rw [← h.restore,shift,shift,shift,treeMap_map]
  have m : shiftVal i (j-i) ∘ shiftVal 1 (i-1) = shiftVal 1 (j-1) := by
    funext p;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
  rw [m]
end R5ZFan
