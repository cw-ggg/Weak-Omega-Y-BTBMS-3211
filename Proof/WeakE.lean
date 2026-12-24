import QBase

/-! The ordinary BTBMS entry for weak ω-Y. Parents are printed one-based. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace WeakE
open KCheck TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second

/-- The first digit 3 has already been used to select `limitChild 3`. -/
def address : List Nat := [2,1,2,0,1,1,0,1,0,0,1,0,0,0,1,2,1,0,0,1,0,0,0]

def E := wrap (Expr.ofColumns [two 2 2, two 3 2, bare 4])
def height (n : Nat) := Expr.ofColumns (two 2 2 :: List.replicate (n+1) (two 3 2))
def En (n : Nat) := wrap (height n)
def T := KCheck.QB.block 0

theorem checkE : Checked ⟨address, 23, "(0)(1^(2,2)(3,2)(4))"⟩ E :=
  ⟨by decide +kernel, rfl, rfl⟩

theorem pathE : walk (limitChild 3) address = some E := checkE.path
theorem generatedE : Generated E := checkE.generated
theorem generatedT : Generated T := QB.blockGenerated 0

theorem height_succ (n : Nat) : height (n+1) = (height n).snoc (two 3 2) := by
  unfold height Expr.ofColumns
  rw [List.replicate_succ', ← List.cons_append, List.foldl_append]
  rfl

private def focus : Focus := ⟨4,5,.nil,0,false⟩
private def rest := Expr.snoc .nil (bare 4)

/-- The empty query retains the whole donor. Its two parents are below the root. -/
private theorem copies (j n : Nat) :
    loop focus rest (two 3 2).entries j n = List.replicate n (two 3 2) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop, ih, List.replicate_succ]
    simp [prepend, focus, rest, two, bare, Column.entries, replace, raise,
      Column.ofEntries, TBMSY.Band.list_columns, Expr.columns]

theorem expand (n : Nat) : Raw.fs E n = some (En n) := by
  let x := (height 0).snoc (bare 4)
  change (splice 2 x focus n).map wrap = _
  have step : splice 2 x focus n = some (height n) := by
    unfold splice
    rw [if_neg (by decide +kernel)]
    have keep : retain 4 1 (two 3 2).entries [] = (two 3 2).entries := by decide +kernel
    change (if 0 < n ∧ rest = .nil ∧ retain 4 1 (two 3 2).entries [] = [] then none else
      some (replace 0 0 (loop focus rest (retain 4 1 (two 3 2).entries []) 0 n) 0 x)) = _
    rw [if_neg (by simp [rest]), keep, copies, show x = (height 0).snoc (bare 4) from rfl,
      replace, fixed0, height, TBMSY.Band.list_columns, height, List.replicate_succ (n := n)]
    rfl
  rw [step]; rfl

theorem pathEn (n : Nat) : walk (limitChild 3) (address ++ [n]) = some (En n) := by
  apply appendWalk pathE
  rw [walk, if_neg (by decide), expand, Option.bind_some, walk]

theorem generatedEn (n : Nat) : Generated (En n) := ⟨3, walk_path (pathEn n)⟩

private theorem wrap_lt {x y : Expr} (h : ExprLt x y) : ExprLt (wrap x) (wrap y) := by
  apply lt_after_prefix one []
  change (match TBMS.Native.cmp x y with | .eq => Ordering.eq | d => d) = .lt
  unfold ExprLt at h
  rw [h]

theorem En_lt_succ (n : Nat) : ExprLt (En n) (En (n+1)) := by
  apply wrap_lt
  rw [height_succ]
  exact prefix_lt_snoc _ _

theorem En_lt_E (n : Nat) : ExprLt (En n) E := by
  apply wrap_lt
  cases n with
  | zero => exact prefix_lt_snoc (height 0) (bare 4)
  | succ n =>
    unfold height Expr.ofColumns
    rw [List.replicate_succ, List.replicate_succ]
    exact lt_after_prefix (height 0) (List.replicate n (two 3 2)) (a := two 3 2)
      (b := bare 4) (by decide +kernel)

theorem E_lt_T : ExprLt E T := by unfold ExprLt; decide +kernel

theorem ascending (n : Nat) : ExprLt (En n) (En (n+1)) ∧ ExprLt (En (n+1)) E ∧ ExprLt E T :=
  ⟨En_lt_succ n, En_lt_E (n+1), E_lt_T⟩

theorem zero (n : Nat) : Raw.fs (En (n+1)) 0 = some (En n) := by
  unfold En
  rw [height_succ]
  let x := wrap ((height n).snoc (two 3 2))
  let f : Focus := ⟨2, 2 + (height n).columns.length + 1, bare 3, 1, false⟩
  change splice 0 x f 0 = _
  unfold splice
  rw [if_neg (by simp [f, x, wrap, Expr.columns, one]; omega)]
  change some (wrap (Expr.ofColumns ((raise 0 0 (height n)).columns ++ []))) = _
  rw [fixed0, List.append_nil, height, TBMSY.Band.list_columns]

/-- Any number of final `(3,2)` columns can be removed while retaining the first. -/
theorem zeros (n k : Nat) : walk (En (n+k)) (List.replicate k 0) = some (En n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, List.replicate_succ, walk, if_neg (by simp [En, wrap]), zero,
      Option.bind_some, ih]

theorem pathZeros (n k : Nat) :
    walk (limitChild 3) (address ++ ((n+k) :: List.replicate k 0)) = some (En n) := by
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    appendWalk (pathEn (n+k)) (zeros n k)

theorem pathZero (n : Nat) : walk (limitChild 3) (address ++ [n+1,0]) = some (En n) :=
  pathZeros n 1

#print axioms checkE
#print axioms pathE
#print axioms generatedE
#print axioms generatedT
#print axioms height_succ
#print axioms expand
#print axioms pathEn
#print axioms generatedEn
#print axioms En_lt_succ
#print axioms En_lt_E
#print axioms E_lt_T
#print axioms ascending
#print axioms zero
#print axioms zeros
#print axioms pathZeros
#print axioms pathZero
end WeakE
