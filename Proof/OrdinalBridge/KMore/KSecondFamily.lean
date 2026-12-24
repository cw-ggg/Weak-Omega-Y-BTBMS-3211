import OrdinalBridge.KMore.KSecond

/-! Literal families for the second restart construction. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

namespace KCheck.UnderK.Second
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

/-- The n single-height columns after V at owner p. -/
def tail (p : Nat) : Nat → List Column
  | 0 => []
  | n+1 => tail p n ++ [single (p+4+n)]

def Z (p n : Nat) := Expr.ofColumns ((V p).columns ++ tail p n)
def block (n : Nat) := wrap (Z 1 n)
def control := wrap ((V 1).snoc ((single 5).snoc 5 .nil))

theorem atControl : walk S₂ [1,1] = some control := by decide +kernel

private def focus : Focus := ⟨5,6,single 5,0,false⟩
private def rest := Expr.snoc .nil ((single 5).snoc 5 .nil)

private theorem loopStep (j n : Nat) :
    loop focus rest [] j (n+1) = single (5+j) :: loop focus rest [] (j+1) n := by
  rw [loop]
  simp [prepend, focus, rest, single, row, bare, Column.entries, raised, replace,
    raise, raiseColumn, bump, Column.ofEntries, TBMSY.Band.list_columns, Expr.columns,
    show 6+j = 5+j+1 by omega]

private theorem loopAppend (j n : Nat) : loop focus rest [] j (n+1) =
    loop focus rest [] j n ++ [single (5+j+n)] := by
  induction n generalizing j with
  | zero => rw [loopStep]; rfl
  | succ n ih =>
    rw [loopStep, ih, loopStep j n, List.cons_append, show 5+(j+1)+n = 5+j+(n+1) by omega]

private theorem loopTail (n : Nat) : loop focus rest [] 0 n = tail 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loopAppend, ih, tail]

/-- The scan against the previous single height consumes the whole donor. -/
theorem expand (n : Nat) : Raw.fs control n = some (block n) := by
  have e : retain 5 1 (single 4).entries (single 5).entries = [] := by decide +kernel
  have step : splice 2 ((V 1).snoc ((single 5).snoc 5 .nil)) focus n = some (Z 1 n) := by
    unfold splice
    rw [if_neg (by decide)]
    change (if 0 < n ∧ rest = .nil ∧ retain 5 1 (single 4).entries (single 5).entries = []
      then none else some (replace 0 0 (loop focus rest
        (retain 5 1 (single 4).entries (single 5).entries) 0 n) 0
          ((V 1).snoc ((single 5).snoc 5 .nil)))) = _
    rw [if_neg (by simp [rest]), e, loopTail, replace, fixed0]
    rfl
  change (splice 2 ((V 1).snoc ((single 5).snoc 5 .nil)) focus n).map wrap = _
  rw [step]; rfl

theorem toBlock (n : Nat) : walk S₂ [1,1,n] = some (block n) := by
  apply appendWalk (q := [n]) atControl
  rw [walk, if_neg (by decide), expand, Option.bind_some, walk]

theorem blockPath (n : Nat) : walk (limitChild 3) (Seed.S₂.path ++ [1,1,n]) = some (block n) :=
  appendWalk checkS₂.path (toBlock n)

theorem blockGenerated (n : Nat) : Generated (block n) := ⟨3, walk_path (blockPath n)⟩

theorem Z_succ (p n : Nat) : Z p (n+1) = (Z p n).snoc (single (p+4+n)) := by
  unfold Z Expr.ofColumns
  rw [tail, ← List.append_assoc, List.foldl_append]; rfl

def headM (p : Nat) := row p (Expr.ofColumns [two (p+1) (p+1), doubleH (p+2)])
def resumed (p n : Nat) := (headM p).snoc 1 (Z p n)
def restart (n : Nat) := ((block n).snoc (resumed 2 n)).snoc (resumed 3 n)
def lastControl (n : Nat) := (block n).snoc ((headM 2).snoc 2 .nil)

private theorem liftLt {x y : Expr} (h : ExprLt x y) : columnCmp (row 1 x) (row 1 y) = .lt := by
  change (match TBMS.Native.cmp x y with | .eq => Ordering.eq | d => d) = .lt
  unfold ExprLt at h
  rw [h]

theorem lower (n : Nat) : ExprLt (block n) (restart n) :=
  _root_.trans (prefix_lt_snoc _ _) (prefix_lt_snoc _ _)

theorem upper (n : Nat) : ExprLt (restart n) (block (n+1)) := by
  have t : ExprLt (Z 1 n) (Z 1 (n+1)) := by rw [Z_succ]; exact prefix_lt_snoc _ _
  exact lt_after_prefix one [resumed 2 n, resumed 3 n] (liftLt t)

theorem blockBelow (n : Nat) : ExprLt (block n) S₂ := by
  cases n with
  | zero => unfold ExprLt; decide +kernel
  | succ n =>
    have t : ExprLt (Z 1 (n+1)) ((V 1).snoc (doubleH 5)) := by
      have u : ∃ cs, tail 1 (n+1) = single 5 :: cs := by
        induction n with
        | zero => exact ⟨[], rfl⟩
        | succ n ih =>
          obtain ⟨cs, e⟩ := ih
          rw [tail, e]; exact ⟨_, rfl⟩
      obtain ⟨cs, e⟩ := u
      rw [Z, e, Expr.ofColumns, List.foldl_append]
      exact lt_after_prefix (V 1) cs (a := single 5) (by decide +kernel)
    exact lt_after_prefix one [] (liftLt t)

theorem interleave (n : Nat) : ExprLt e32120110 (block n) ∧ ExprLt (block n) (restart n) ∧
    ExprLt (restart n) (block (n+1)) ∧ ExprLt (block (n+1)) S₂ := by
  refine ⟨?_, lower n, upper n, blockBelow _⟩
  induction n with
  | zero => unfold ExprLt; decide +kernel
  | succ n ih => exact _root_.trans ih (_root_.trans (lower n) (upper n))

theorem raiseZ (n d : Nat) : raise 2 d (Z 1 n) = Z (1+d) n := by
  induction n with
  | zero =>
    change raise 2 d (V 1) = V (1+d)
    simp [V, Expr.ofColumns, row, single, two, bare, raise, raiseColumn, bump, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc]
  | succ n ih =>
    rw [Z_succ, Z_succ, raise, ih]
    simp [single, row, bare, raise, raiseColumn, bump, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem retained (n : Nat) :
    retain 2 1 (row 1 (Z 1 n)).entries (headM 2).entries = (row 1 (Z 1 n)).entries := by
  have big : TBMS.Native.cmp (Z 2 n) (Expr.ofColumns [two 3 3, doubleH 4]) = .gt := by
    rw [TBMS.Native.cmp, expr_comparators, Z, TBMSY.Band.list_columns]; rfl
  change retain 2 1 [(1,Z 1 n)] [(2, Expr.ofColumns [two 3 3, doubleH 4])] = _
  rw [retain]
  simp only [raiseZ, Nat.reduceAdd, big, retain]
  rfl

/-- The final two-copy step, with a fixed pointer 1 and translated heights. -/
theorem finalStep (n : Nat) : Raw.fs (lastControl n) 2 = some (restart n) := by
  change splice 0 (lastControl n) ⟨2,3,headM 2,0,false⟩ 2 = _
  let rest := Expr.snoc .nil ((headM 2).snoc 2 .nil)
  change some (replace 0 0 (loop ⟨2,3,headM 2,0,false⟩ rest
    (retain 2 1 (row 1 (Z 1 n)).entries (headM 2).entries) 0 2) 0 (lastControl n)) = _
  rw [retained, lastControl, replace, fixed0]
  simp only [loop, prepend, rest, row, Column.entries, List.nil_append, List.map_cons,
    List.map_nil, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, raiseZ, replace, raise,
    Expr.columns, TBMSY.Band.list_columns, reduceCtorEq, if_false]
  rfl

/-- The control immediately before copying the first external row. -/
def firstControl (n : Nat) := one.snoc ((row 1 (Z 1 n)).snoc 1 .nil)
def pair (n : Nat) := (block n).snoc (row 2 (Z 2 n))

private theorem firstRaise (n : Nat) : raise 1 1 (Z 1 n) = Z 2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Z_succ, Z_succ, raise, ih]
    simp [single, row, bare, raise, raiseColumn, bump, Nat.add_comm, Nat.add_left_comm]

theorem firstStep (n : Nat) : Raw.fs (firstControl n) 2 = some (pair n) := by
  change splice 0 (firstControl n) ⟨1,2,row 1 (Z 1 n),0,false⟩ 2 = _
  let rest := Expr.snoc .nil ((row 1 (Z 1 n)).snoc 1 .nil)
  change some (replace 0 0 (loop ⟨1,2,row 1 (Z 1 n),0,false⟩ rest (retain 1 1 [] (row 1 (Z 1 n)).entries) 0 2) 0 (firstControl n)) = _
  rw [retain, firstControl, replace, fixed0]
  simp only [loop, prepend, rest, row, Column.entries, List.nil_append, List.map_cons,
    List.map_nil, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, replace, raise,
    Expr.columns, TBMSY.Band.list_columns, reduceCtorEq, if_false, raised, fixed0, firstRaise]
  rfl

#print axioms atControl
#print axioms expand
#print axioms toBlock
#print axioms blockPath
#print axioms blockGenerated
#print axioms Z_succ
#print axioms lower
#print axioms upper
#print axioms blockBelow
#print axioms interleave
#print axioms raiseZ
#print axioms firstStep
#print axioms finalStep
end KCheck.UnderK.Second
