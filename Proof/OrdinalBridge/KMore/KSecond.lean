import OrdinalBridge.KMore.KMore

/-! The second pair in crossKsecond/audit.py, with the exact seed() address. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace KCheck.UnderK.Second
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

/- Parents in the physical notation are one-based. -/
def bare (p : Nat) : Column := .snoc .nil p .nil
def two (p q : Nat) := (bare p).snoc q .nil
def row (p : Nat) (x : Expr) : Column := .snoc .nil p x
def single (p : Nat) := row p (.snoc .nil (bare (p+1)))
def doubleH (p : Nat) := row p ((Expr.snoc .nil (bare (p+1))).snoc (bare (p+1)))
def V (p : Nat) := Expr.ofColumns [two (p+1) (p+1),
  row (p+2) (.snoc .nil (two (p+3) (p+1))), single (p+3)]
def wrap (x : Expr) := one.snoc (row 1 x)

def S₂ := wrap ((V 1).snoc (doubleH 5))
def P₂ := S₂.snoc .nil

namespace Seed

/-- The audit goes directly from R to S in 20 zeros, bypassing the older P. -/
def toS := List.replicate 20 0

def toP₂ : List Nat :=
  [1,1,1,2,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,
   0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]

def P₂ : Archive.Entry :=
  ⟨Data.R.path ++ toS ++ toP₂, 374, "(0)(1^(2,2)(3^(4,2))(4^(5))(5^(6)(6)))(0)"⟩
def S₂ : Archive.Entry :=
  ⟨P₂.path ++ [0], 375, "(0)(1^(2,2)(3^(4,2))(4^(5))(5^(6)(6)))"⟩
end Seed

theorem appendWalk {x y z : Expr} {p q : List Nat}
    (h : walk x p = some y) (k : walk y q = some z) : walk x (p ++ q) = some z := by
  induction p generalizing x with
  | nil =>
    rw [walk] at h
    obtain rfl := Option.some.inj h
    exact k
  | cons n p ih =>
    rw [walk] at h
    split at h
    · contradiction
    next ne =>
      obtain ⟨t, ht, rest⟩ := Option.bind_eq_some_iff.mp h
      rw [List.cons_append, walk, if_neg ne, ht, Option.bind_some]
      exact ih rest

theorem fromR : walk R Seed.toS = some S := by decide +kernel
theorem fromS : walk S Seed.toP₂ = some P₂ := by decide +kernel

theorem checkP₂ : Checked Seed.P₂ P₂ :=
  ⟨appendWalk (appendWalk checkR.path fromR) fromS, rfl, rfl⟩

theorem child (n : Nat) : Raw.fs P₂ n = some S₂ := rfl

theorem checkS₂ : Checked Seed.S₂ S₂ := by
  refine ⟨appendWalk checkP₂.path ?_, rfl, rfl⟩
  rw [walk, if_neg (by decide), child, Option.bind_some, walk]

theorem generated : Generated e32120110 ∧ Generated S₂ ∧ Generated P₂ ∧ Generated S :=
  ⟨check32120110.generated, checkS₂.generated, checkP₂.generated, checkS.generated⟩

theorem ascending : ExprLt e32120110 S₂ ∧ ExprLt S₂ P₂ ∧ ExprLt P₂ S := by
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

theorem belowP₂ (x : Expr) : ExprLt x P₂ ↔ ExprLt x S₂ ∨ x = S₂ := by
  constructor
  · unfold ExprLt TBMS.Native.cmp P₂
    rw [expr_comparators, Expr.columns, ← cmp_eq_iff x S₂, TBMS.Native.cmp, expr_comparators]
    exact lexLast
  · rintro (h | rfl)
    · exact _root_.trans h ascending.2.1
    · exact ascending.2.1

abbrev ThroughP₂ := {x : Expr // Generated x ∧ (ExprLt x P₂ ∨ x = P₂)}
def earlier (x y : ThroughP₂) := ExprLt x.val y.val
def atS₂ : ThroughP₂ := ⟨S₂, checkS₂.generated, .inl ascending.2.1⟩
def atP₂ : ThroughP₂ := ⟨P₂, checkP₂.generated, .inr rfl⟩

theorem rankP₂ [IsWellOrder ThroughP₂ earlier] :
    Ordinal.typein earlier atP₂ = Ordinal.typein earlier atS₂ + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_iff.mpr ((Ordinal.typein_lt_typein earlier).mpr
    (show earlier atS₂ atP₂ from ascending.2.1)))
  apply le_of_forall_lt
  intro t h
  obtain ⟨x, rfl⟩ := Ordinal.typein_surj earlier (h.trans (Ordinal.typein_lt_type earlier atP₂))
  rcases (belowP₂ x.val).mp ((Ordinal.typein_lt_typein earlier).mp h) with lt | eq
  · exact ((Ordinal.typein_lt_typein earlier).mpr (show earlier x atS₂ from lt)).trans
      (Order.lt_succ _)
  · rw [show x = atS₂ from Subtype.ext eq]
    exact Order.lt_succ _

theorem treeRankP₂ (h : Acc Raw.Step P₂) :
    h.rank = (h.inv (show Raw.Step S₂ P₂ from ⟨by decide, 0, child 0⟩)).rank + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_iff.mpr (h.rank_lt_of_rel
    (show Raw.Step S₂ P₂ from ⟨by decide, 0, child 0⟩)))
  rw [h.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨x, _, n, e⟩
  rw [child] at e
  obtain rfl := Option.some.inj e
  exact le_rfl

#print axioms appendWalk
#print axioms fromR
#print axioms fromS
#print axioms checkP₂
#print axioms child
#print axioms checkS₂
#print axioms generated
#print axioms ascending
#print axioms belowP₂
#print axioms rankP₂
#print axioms treeRankP₂
end KCheck.UnderK.Second
