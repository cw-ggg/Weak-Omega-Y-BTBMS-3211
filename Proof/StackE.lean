import WeakE

/-! A stack of identical inner columns below `En 0`. Parent numbers are one-based. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace WeakE
open KCheck TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second

def F := wrap (Expr.ofColumns [two 2 2, bare 3])
def Fheight (n : Nat) := Expr.ofColumns (List.replicate (n+1) (two 2 2))
def Fn (n : Nat) := wrap (Fheight n)

theorem fromEn0 : walk (En 0) [1,0,1,0,0] = some F := by decide +kernel

theorem pathFviaE : walk (limitChild 3) (address ++ [0,1,0,1,0,0]) = some F := by
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    appendWalk (pathEn 0) fromEn0

/-- The direct address including the initial `Limit` index is 3211. -/
theorem checkF : Checked ⟨[2,1,1], 3, "(0)(1^(2,2)(3))"⟩ F :=
  ⟨by decide +kernel, rfl, rfl⟩

theorem pathF : walk (limitChild 3) [2,1,1] = some F := checkF.path
theorem generatedF : Generated F := checkF.generated
theorem F_lt_En0 : ExprLt F (En 0) := by unfold ExprLt; decide +kernel

theorem Fheight_succ (n : Nat) : Fheight (n+1) = (Fheight n).snoc (two 2 2) := by
  unfold Fheight Expr.ofColumns
  rw [List.replicate_succ', List.foldl_append]
  rfl

private def focusF : Focus := ⟨3,4,.nil,0,false⟩
private def restF := Expr.snoc .nil (bare 3)

/-- Both parents of the copied column are strictly below the root 3. -/
private theorem copiesF (j n : Nat) :
    loop focusF restF (two 2 2).entries j n = List.replicate n (two 2 2) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop, ih, List.replicate_succ]
    simp [prepend, focusF, restF, two, bare, Column.entries, replace, raise,
      Column.ofEntries, TBMSY.Band.list_columns, Expr.columns]

theorem expandF (n : Nat) : Raw.fs F n = some (Fn n) := by
  let x := (Fheight 0).snoc (bare 3)
  change (splice 2 x focusF n).map wrap = _
  have step : splice 2 x focusF n = some (Fheight n) := by
    unfold splice
    rw [if_neg (by decide +kernel)]
    have keep : retain 3 1 (two 2 2).entries [] = (two 2 2).entries := by decide +kernel
    change (if 0 < n ∧ restF = .nil ∧ retain 3 1 (two 2 2).entries [] = [] then none else
      some (replace 0 0 (loop focusF restF (retain 3 1 (two 2 2).entries []) 0 n) 0 x)) = _
    rw [if_neg (by simp [restF]), keep, copiesF, show x = (Fheight 0).snoc (bare 3) from rfl,
      replace, fixed0, Fheight, TBMSY.Band.list_columns, Fheight, List.replicate_succ (n := n)]
    rfl
  rw [step]; rfl

theorem pathFn (n : Nat) : walk (limitChild 3) [2,1,1,n] = some (Fn n) := by
  apply appendWalk pathF (q := [n])
  rw [walk, if_neg (by decide), expandF, Option.bind_some, walk]

theorem generatedFn (n : Nat) : Generated (Fn n) := ⟨3, walk_path (pathFn n)⟩

private theorem wrapLtF {x y : Expr} (h : ExprLt x y) : ExprLt (wrap x) (wrap y) := by
  apply lt_after_prefix one []
  change (match TBMS.Native.cmp x y with | .eq => Ordering.eq | d => d) = .lt
  unfold ExprLt at h
  rw [h]

theorem Fn_lt_succ (n : Nat) : ExprLt (Fn n) (Fn (n+1)) := by
  apply wrapLtF
  rw [Fheight_succ]
  exact prefix_lt_snoc _ _

theorem Fn_lt_F (n : Nat) : ExprLt (Fn n) F := by
  apply wrapLtF
  cases n with
  | zero => exact prefix_lt_snoc (Fheight 0) (bare 3)
  | succ n =>
    unfold Fheight Expr.ofColumns
    rw [List.replicate_succ, List.replicate_succ]
    exact lt_after_prefix (Fheight 0) (List.replicate n (two 2 2)) (a := two 2 2)
      (b := bare 3) (by decide +kernel)

theorem ascendingF (n : Nat) : ExprLt (Fn n) (Fn (n+1)) ∧ ExprLt (Fn (n+1)) F ∧
    ExprLt F (En 0) := ⟨Fn_lt_succ n, Fn_lt_F _, F_lt_En0⟩

#print axioms fromEn0
#print axioms pathFviaE
#print axioms checkF
#print axioms pathF
#print axioms generatedF
#print axioms F_lt_En0
#print axioms Fheight_succ
#print axioms expandF
#print axioms pathFn
#print axioms generatedFn
#print axioms Fn_lt_succ
#print axioms Fn_lt_F
#print axioms ascendingF
end WeakE
