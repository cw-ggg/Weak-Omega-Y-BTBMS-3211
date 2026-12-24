import OrdinalBridge.KCheck.KCheck
import OrdinalBridge.KMore.KSecond

/-! The double-bare family. Parent numbers below are the printed one-based numbers. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace KCheck.QB
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw UnderK.Second

def S₁ := wrap ((V 1).snoc (single 5))
theorem toS₁ : walk S₂ [0] = some S₁ := by decide +kernel
theorem generatedS₁ : Generated S₁ := ⟨3, walk_path (appendWalk checkS₂.path toS₁)⟩

def plus := qb.snoc .nil
def cap := wrap (Expr.ofColumns [two 2 2, (two 3 3).snoc 3 .nil])
def capEntry : Archive.Entry :=
  ⟨[2,1,2,0,1,1,0,1,0,0,1,0,0,0,2], 15, "(0)(1^(2,2)(3,3,3))"⟩
def plusEntry : Archive.Entry :=
  ⟨[2,1,2,0,1,1,0,1,0,0,1,0,0,0,2,3,1,1,0,1,0,0,1,0,0,0,1,0,0,0,0,1,1,0,1,0,0,1,0,0,0,1,0,0,0,
    0,1,0,1,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,2,0,0,0,1,0,0,0,1,0,0,0,0], 89, "(0)(1^(2,2)(3,3)(4,4))(0)"⟩

theorem checkPlus : Checked plusEntry plus := ⟨by decide +kernel, rfl, rfl⟩
theorem checkCap : Checked capEntry cap := ⟨by decide +kernel, rfl, rfl⟩
theorem child (n : Nat) : Raw.fs plus n = some qb := rfl

theorem generated : Generated qb ∧ Generated plus ∧ Generated cap ∧
    Generated UnderK.e32120110 ∧ Generated S₁ ∧ Generated S₂ :=
  ⟨checkQb.generated, checkPlus.generated, checkCap.generated,
    UnderK.check32120110.generated, generatedS₁, checkS₂.generated⟩

theorem ascending : ExprLt qb plus ∧ ExprLt plus cap ∧ ExprLt cap UnderK.e32120110 ∧
    ExprLt UnderK.e32120110 S₁ ∧ ExprLt S₁ S₂ := by
  unfold ExprLt
  decide +kernel

/- The omitted last column is minimal. This comparison is over all raw expressions. -/
private theorem lexLast {xs ys : List Column}
    (h : lexRun (xs.map columnCmp) (ys ++ [.nil]) = .lt) :
    lexRun (xs.map columnCmp) ys = .lt ∨ lexRun (xs.map columnCmp) ys = .eq := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .inr rfl
    | cons x xs =>
      simp only [List.nil_append, List.map_cons, lexRun, columnCmp, Column.entries] at h
      cases e : x.comparators <;> cases xs <;> simp [e, lexRun] at h
  | cons y ys ih =>
    cases xs with
    | nil => exact .inl rfl
    | cons x xs =>
      simp only [List.cons_append, List.map_cons, lexRun] at h ⊢
      cases e : columnCmp x y with
      | lt => exact .inl rfl
      | eq => rw [e] at h; exact ih h
      | gt => rw [e] at h; contradiction

theorem belowPlus (x : Expr) : ExprLt x plus ↔ ExprLt x qb ∨ x = qb := by
  constructor
  · unfold ExprLt TBMS.Native.cmp plus
    rw [expr_comparators, Expr.columns, ← cmp_eq_iff x qb, TBMS.Native.cmp, expr_comparators]
    exact lexLast
  · rintro (h | rfl)
    · exact _root_.trans h ascending.1
    · exact ascending.1

abbrev ThroughPlus := {x : Expr // Generated x ∧ (ExprLt x plus ∨ x = plus)}
def earlier (x y : ThroughPlus) := ExprLt x.val y.val
def atQb : ThroughPlus := ⟨qb, checkQb.generated, .inl ascending.1⟩
def atPlus : ThroughPlus := ⟨plus, checkPlus.generated, .inr rfl⟩

theorem rankPlus [IsWellOrder ThroughPlus earlier] :
    Ordinal.typein earlier atPlus = Ordinal.typein earlier atQb + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_iff.mpr ((Ordinal.typein_lt_typein earlier).mpr
    (show earlier atQb atPlus from ascending.1)))
  apply le_of_forall_lt
  intro t h
  obtain ⟨x, rfl⟩ := Ordinal.typein_surj earlier (h.trans (Ordinal.typein_lt_type earlier atPlus))
  rcases (belowPlus x.val).mp ((Ordinal.typein_lt_typein earlier).mp h) with lt | eq
  · exact ((Ordinal.typein_lt_typein earlier).mpr (show earlier x atQb from lt)).trans
      (Order.lt_succ _)
  · rw [show x = atQb from Subtype.ext eq]
    exact Order.lt_succ _

theorem treeRankPlus (h : Acc Raw.Step plus) :
    h.rank = (h.inv (show Raw.Step qb plus from ⟨by decide, 0, child 0⟩)).rank + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_iff.mpr (h.rank_lt_of_rel
    (show Raw.Step qb plus from ⟨by decide, 0, child 0⟩)))
  rw [h.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨x, _, n, e⟩
  rw [child] at e
  obtain rfl := Option.some.inj e
  exact le_rfl

theorem adjacent (x : Expr) : ¬ (ExprLt qb x ∧ ExprLt x plus) := by
  rintro ⟨a,b⟩
  rcases (belowPlus x).mp b with c | rfl
  · exact irrefl _ (_root_.trans a c)
  · exact irrefl _ a

/-- M has the dummy root and the first non-dummy row. -/
def M (p : Nat) := Expr.ofColumns [two (p+1) (p+1), two (p+2) (p+2)]
def chain (p q : Nat) : Nat → List Column
  | 0 => []
  | n+1 => chain p q n ++ [two (p+n) q]

def Z (p n : Nat) := (chain (p+3) (p+2) n).foldl Expr.snoc (M p)
def block (n : Nat) := wrap (Z 1 n)

theorem Z_succ (p n : Nat) : Z p (n+1) = (Z p n).snoc (two (p+3+n) (p+2)) := by
  unfold Z
  rw [chain, List.foldl_append]; rfl

private def focus : Focus := ⟨4,5,bare 4,0,false⟩
private def rest := Expr.snoc .nil (two 4 4)
private def donor : List (Nat × Expr) := [(3,.nil)]

private theorem loopStep (j n : Nat) :
    loop focus rest donor j (n+1) = two (4+j) 3 :: loop focus rest donor (j+1) n := by
  rw [loop]
  simp [prepend, focus, rest, two, bare, donor, Column.entries, raised, replace,
    raise, bump, Column.ofEntries, TBMSY.Band.list_columns, Expr.columns]

private theorem loopAppend (j n : Nat) : loop focus rest donor j (n+1) =
    loop focus rest donor j n ++ [two (4+j+n) 3] := by
  induction n generalizing j with
  | zero => rw [loopStep]; rfl
  | succ n ih =>
    rw [loopStep, ih, loopStep j n, List.cons_append, show 4+(j+1)+n = 4+j+(n+1) by omega]

private theorem loopTail (n : Nat) : loop focus rest donor 0 n = chain 4 3 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loopAppend, ih, chain]

/-- A single empty query consumes exactly one of the two donor heads. -/
theorem expand (n : Nat) : Raw.fs qb n = some (block n) := by
  let x := (M 1).snoc (two 4 4)
  have step : splice 2 x focus n = some (Z 1 n) := by
    unfold splice
    rw [if_neg (by decide +kernel)]
    have e : retain 4 1 (two 3 3).entries (bare 4).entries = donor := by decide +kernel
    change (if 0 < n ∧ rest = .nil ∧ (retain 4 1 (two 3 3).entries (bare 4).entries) = []
      then none else some (replace 0 0 (loop focus rest (retain 4 1 (two 3 3).entries (bare 4).entries) 0 n) 0 x)) = _
    rw [if_neg (by simp [rest]), e, loopTail, show x = (M 1).snoc (two 4 4) from rfl, replace,
      fixed0, Expr.ofColumns, List.foldl_append]
    rfl
  change (splice 2 x focus n).map wrap = _
  rw [step]; rfl

theorem blockPath (n : Nat) : walk (limitChild 3) (Archive.qb.path ++ [n]) = some (block n) := by
  apply appendWalk checkQb.path
  rw [walk, if_neg (by decide), expand, Option.bind_some, walk]

theorem blockGenerated (n : Nat) : Generated (block n) := ⟨3, walk_path (blockPath n)⟩

#print axioms checkPlus
#print axioms checkCap
#print axioms child
#print axioms generated
#print axioms ascending
#print axioms belowPlus
#print axioms adjacent
#print axioms rankPlus
#print axioms treeRankPlus
#print axioms expand
#print axioms blockPath
#print axioms blockGenerated
end KCheck.QB
