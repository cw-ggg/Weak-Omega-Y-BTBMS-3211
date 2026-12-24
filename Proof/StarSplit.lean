import LetterCopy
import OrdinalBridge.KMore.KTrim

/-! §3. An explicit star-to-star descent at the single initial head, with arbitrary multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LetterHeight
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second

/-- `P` may be empty. The control is the final single bare column of the height. -/
theorem special (b : Expr) (P : Column) (p : Nat) (h : Expr) (k : Nat) (hk : 0 < k) :
    Raw.fs (b.snoc (P.snoc (p+1) (h.snoc (bare (b.columns.length+1)))))
      (if P = .nil then k-1 else k) =
    some (b.snoc (TBMS.Floor.refine P (p+1) (List.replicate k h))) := by
  have e : ∀ (u : Nat), locate (u+1) (h.snoc (bare (u+1))) =
      some ⟨u+1,u+1+h.columns.length+1,.nil,0,true⟩ := by
    intro u
    simp [bare, locate]
  rw [Raw.fs, run, Nat.zero_add, e]
  by_cases hp : P = .nil
  · simp [hp, dropLast, Nat.sub_add_cancel hk]
  · simp [hp, dropLast]

def pile (u n : Nat) := Expr.ofColumns (stack u n)

theorem pile_succ (u n : Nat) : pile u (n+1) = (pile u n).snoc (two (u+1) (u+1)) := by
  unfold pile stack Expr.ofColumns
  rw [List.replicate_succ', List.foldl_append]; rfl

@[simp] theorem pile_length (u n : Nat) : (pile u n).columns.length = n := by
  simp [pile, stack, TBMSY.Band.list_columns]

theorem pile_raise (r d u n : Nat) (hr : r ≤ u+1) :
    raise r d (pile u n) = pile (u+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pile_succ, pile_succ, raise, ih]
    simp [two, bare, raiseColumn, raise, bump, if_neg (not_lt.mpr hr), Nat.add_right_comm]

/-- Last inner column `(2,1^h)` in printed notation. -/
def shell (n : Nat) (h : Expr) := wrap ((pile 1 n).snoc ((bare 2).snoc 1 h))

def ready (n : Nat) := wrap ((pile 1 n).snoc (bare 2))

def extra (n : Nat) (h : Expr) :=
  wrap (((pile 1 n).snoc (bare 2)).snoc (row (n+3) h))

/-- The donor is the active enclosing slot itself. `insertHigh` closes its hole. -/
theorem from_star (n : Nat) :
    Raw.fs (wrap (pile 1 (n+1))) 1 = some (shell n (pile (n+2) n)) := by
  let h := (pile 1 n).snoc (two 2 2)
  let f : Focus := ⟨2,2+n+1,bare 2,1,false⟩
  rw [pile_succ]
  change splice 0 (wrap h) ⟨2,2+(pile 1 n).columns.length+1,bare 2,1,false⟩ 1 = _
  rw [pile_length]
  change splice 0 (wrap h) f 1 = _
  unfold splice
  rw [if_neg (by simp [wrap, one, Expr.columns, f]; omega)]
  have ret : retain 2 (n+1) [(1,h)] [(2,.nil)] = [(1,h)] := by
    rw [retain]
    have gt : TBMS.Native.cmp (raise 2 (n+1) h) .nil = .gt := by
      rw [TBMS.Native.cmp, expr_comparators, raised_columns]
      simp only [h, Expr.columns, List.map_append, List.map_cons, List.map_nil]
      cases (pile 1 n).columns <;> rfl
    simp only [gt, retain]
  have gap : 2+n+1-2 = n+1 := by omega
  simp only [f, gap]
  have ret' : retain 2 (n+1) ((wrap h).columns[2-0-1]?.getD Column.nil).entries (bare 2).entries = [(1,h)] := ret
  rw [ret', if_neg (by simp)]
  change some (replace 0 0 (loop f .nil [(1,h)] 0 1) 1 (wrap h)) = _
  rw [loop, loop]
  have high : insertHigh 2 (n+1) 1 [] [(1,h)] = [(1,pile (n+2) n)] := by
    change [((1 : Nat), replace 2 (n+1) [] 0 ((pile 1 n).snoc (two 2 2)))] = _
    rw [replace, List.append_nil, Trim.recover, pile_raise _ _ _ _ (by decide),
      show 1+(n+1) = n+2 by omega]
  have fresh : prepend f .nil [(1,h)] 0 [] = [(bare 2).snoc 1 (pile (n+2) n)] := by
    simp only [prepend, f, if_true, gap, Nat.zero_mul, Nat.zero_add, Nat.one_mul, high]
    rfl
  rw [fresh]
  change some (wrap (replace 0 0 [(bare 2).snoc 1 (pile (n+2) n)] 0 h)) = _
  rw [show h = (pile 1 n).snoc (two 2 2) from rfl, replace, fixed0, Expr.ofColumns,
    List.foldl_append, show (pile 1 n).columns.foldl Expr.snoc .nil = pile 1 n from Trim.recover _]
  rfl

/-- The next control reads the initial empty outer column. -/
theorem via_zero (n : Nat) : Raw.fs (shell n .nil) 1 = some (extra n (pile (n+3) n)) := by
  let h := (pile 1 n).snoc (two 2 1)
  let f : Focus := ⟨1,2+n+1,bare 2,1,false⟩
  let after := Expr.snoc .nil (row 1 h)
  change splice 0 (wrap h) ⟨1,2+(pile 1 n).columns.length+1,bare 2,1,false⟩ 1 = _
  rw [pile_length]
  change splice 0 (wrap h) f 1 = _
  unfold splice
  rw [if_neg (by simp [wrap, one, Expr.columns, f]), if_neg (by
    intro t
    have bad : after = .nil := t.2.1
    contradiction)]
  change some (replace 0 0 (loop f after (retain 1 (2+n+1-1) [] [(2,.nil)]) 0 1) 1 (wrap h)) = _
  rw [retain, loop, loop]
  have fresh : prepend f after [] 0 [] = [bare 2, row (n+3) (pile (n+3) n)] := by
    simp only [prepend, f, after, reduceCtorEq, if_false, show 2+n+1-1 = n+2 by omega,
      Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.map_nil, List.append_nil, row, replace,
      show h = (pile 1 n).snoc (two 2 1) from rfl, Trim.recover, pile_raise 1 (n+2) 1 n (by decide),
      bump, if_neg (lt_irrefl 1), show 1+(n+2) = n+3 by omega]
    rfl
  rw [fresh]
  change some (wrap (replace 0 0 [bare 2, row (n+3) (pile (n+3) n)] 0 h)) = _
  rw [show h = (pile 1 n).snoc (two 2 1) from rfl, replace, fixed0, Expr.ofColumns,
    List.foldl_append, show (pile 1 n).columns.foldl Expr.snoc .nil = pile 1 n from Trim.recover _]
  rfl

open KCheck.UnderK.Second.Trim

theorem cut_pile (u n : Nat) : Cut (u+1) n (pile u n) .nil := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [pile_succ]
    exact .step (.ordinary _ (bare _) _ (by omega) (by omega) (.inl (by simp [bare]))) ih

theorem cut_shell (n : Nat) :
    walk (shell n (pile (n+2) n)) (List.replicate n 0) = some (shell n .nil) := by
  apply Cut.walk
  apply Cut.inside one .nil 1
  apply Cut.inside (pile 1 n) (bare 2) 1
  rw [show 0 + one.columns.length + 1 + (pile 1 n).columns.length + 1 = n+2+1 by
    simp [one, Expr.columns]; omega]
  exact cut_pile _ _

theorem cut_extra (n : Nat) :
    walk (extra n (pile (n+3) n)) (List.replicate (n+1) 0) = some (ready n) := by
  let b := (pile 1 n).snoc (bare 2)
  have len : b.columns.length = n+1 := by simp [b, Expr.columns]
  apply Cut.walk
  apply Cut.inside one .nil 1
  change Cut 2 (n+1) (put b .nil (n+3) (pile (n+3) n)) b
  refine Cut.add (n:=1) (Cut.inside (y:=.nil) b .nil (n+3) ?_) (Cut.one ?_)
  · rw [show 2 + b.columns.length + 1 = n+3+1 by omega]
    exact cut_pile _ _
  · exact .ordinary _ _ _ (by omega) (by omega) (.inr (by omega))

theorem cut_tail (u n j : Nat) : Cut (u+1) j (pile u (n+j)) (pile u n) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    rw [← Nat.add_assoc, pile_succ]
    exact .step (.ordinary _ (bare _) _ (by omega) (by omega) (.inl (by simp [bare]))) ih

/-- First reduce to the next higher star, then use two actual ordinary copies. -/
def prepare (D i : Nat) : List Nat := List.replicate (D-i-1) 0 ++
  (1 :: (List.replicate (i+1) 0 ++ (1 :: List.replicate (i+2) 0)))

theorem to_ready {D i : Nat} (h : i < D) :
    walk (WeakE.Fn D) (prepare D i) = some (ready (i+1)) := by
  have cut : walk (WeakE.Fn D) (List.replicate (D-i-1) 0) = some (wrap (pile 1 (i+1+1))) := by
    rw [Fn_eq, star]
    change walk (wrap (pile 1 (D+1))) _ = _
    rw [show D+1 = i+1+1+(D-i-1) by omega]
    exact (Cut.inside one .nil 1 (cut_tail 1 (i+1+1) (D-i-1))).walk
  unfold prepare
  apply appendWalk cut
  apply start (by simp [wrap]) (from_star _)
  apply appendWalk (cut_shell _)
  exact start (by simp [shell, wrap]) (via_zero _) (cut_extra _)

/-- Literal repeated heads at outer column 1. -/
def stars (i k : Nat) := one.snoc (physical 1 (List.replicate k (0, atom i ⊤)))

theorem finish_star (i k : Nat) (hk : 0 < k) :
    Raw.fs (ready (i+1)) (k-1) = some (stars i k) := by
  have e := special one .nil 0 (pile 1 (i+1)) k hk
  change Raw.fs (ready (i+1)) (k-1) = _ at e
  rw [e, stars, physical, List.map_replicate, entry, star]
  unfold TBMS.Floor.refine Column.ofEntries
  have same (P : Column) (j : Nat) :
      (List.replicate j (pile 1 (i+1))).foldl (fun c h => c.snoc 1 h) P =
      (List.replicate j ((1 : Nat),pile 1 (i+1))).foldl (fun c a => c.snoc a.1 a.2) P := by
    induction j generalizing P with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, List.replicate_succ, List.foldl_cons, List.foldl_cons, ih]
  exact congrArg (fun x => some (one.snoc x)) (same .nil k)

/-- For every strictly lower star and positive multiplicity, an explicit nonempty Raw path. -/
theorem split_star {D i k : Nat} (h : i < D) (hk : 0 < k) :
    walk (WeakE.Fn D) (prepare D i ++ [k-1]) = some (stars i k) := by
  apply appendWalk (to_ready h)
  exact start (by simp [ready, wrap]) (finish_star i k hk) rfl

theorem stars_generated {D i k : Nat} (h : i < D) (hk : 0 < k) : Generated (stars i k) :=
  ⟨3, walk_path (appendWalk (WeakE.pathFn D) (split_star h hk))⟩

end LetterHeight
