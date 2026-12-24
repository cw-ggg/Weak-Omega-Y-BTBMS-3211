import OrdinalBridge.KCheck.KCheck

/-! Ordinary BTBMS coordinates between `KCheck.qb` and `KCheck.restartPair`. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace KCheck.UnderK
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

/- The seed supplies the leading digit 3 of each address. -/
namespace Data

def a32120110 : Archive.Entry :=
  ⟨[2,1,2,0,1,1,0], 7, "(0)(1^(2,2)(3^(4,2)))"⟩

def a32120110100 : Archive.Entry :=
  ⟨[2,1,2,0,1,1,0,1,0,0], 10, "(0)(1^(2,2)(3^(4,1)))"⟩

def a321201101001000 : Archive.Entry :=
  ⟨[2,1,2,0,1,1,0,1,0,0,1,0,0,0], 14, "(0)(1^(2,2)(3^(4)))"⟩

def R : Archive.Entry where
  path :=
    [2,1,2,0,1,1,1,1,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,2,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,1,1,1,
     1,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,1,1,1,1,2,0,0,0,1,0,0,0,1,0,0,
     0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
     0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1,1,2,0,0,1,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2]
  steps := 269
  text := "(0)(1^(2,2)(3^(4,2))(4^(5))(5^(6)(6)(6)))(2^(3,3)(4^(5)(5)),1^(3,3)(4^(5,3))(5^(6))(6^(7)(7)(7)))(3^(4,4)(5^(6)(6)),1^(4,4)(5^(6,4))(6^(7))(7^(8)(8)(8)))"

def toP : List Nat := List.replicate 19 0 ++ [1] ++ List.replicate 14 0 ++ [1] ++
  List.replicate 9 0 ++ [1] ++ List.replicate 10 0

def P : Archive.Entry :=
  ⟨R.path ++ toP, 324, "(0)(1^(2,2)(3^(4,2))(4^(5))(5^(6)(6)(6)))(0)"⟩

def S : Archive.Entry :=
  ⟨P.path ++ [0], 325, "(0)(1^(2,2)(3^(4,2))(4^(5))(5^(6)(6)(6)))"⟩

end Data

/- Construct the physical expressions without running the addresses. -/
private def bare (p : Nat) : Column := .snoc .nil p .nil
private def two (p q : Nat) := (bare p).snoc q .nil
private def row (p : Nat) (cs : List Column) : Column := .snoc .nil p (Expr.ofColumns cs)
private def short (c : Column) := Expr.ofColumns [.nil, row 1 [two 2 2, row 3 [c]]]

def e32120110 := short (two 4 2)
def e32120110100 := short (two 4 1)
def e321201101001000 := short (bare 4)

private def body (p : Nat) := Expr.ofColumns
  [two (p+1) (p+1), row (p+2) [two (p+3) (p+1)], row (p+3) [bare (p+4)],
   row (p+4) (List.replicate 3 (bare (p+5)))]
private def resumed (p : Nat) :=
  (row p [two (p+1) (p+1), row (p+2) [bare (p+3), bare (p+3)]]).snoc 1 (body p)

def S := Expr.ofColumns [.nil, .snoc .nil 1 (body 1)]
def P := S.snoc .nil
def R := (S.snoc (resumed 2)).snoc (resumed 3)

theorem check32120110 : Checked Data.a32120110 e32120110 := ⟨by decide +kernel, rfl, rfl⟩
theorem check32120110100 : Checked Data.a32120110100 e32120110100 := ⟨by decide +kernel, rfl, rfl⟩
theorem check321201101001000 : Checked Data.a321201101001000 e321201101001000 :=
  ⟨by decide +kernel, rfl, rfl⟩

theorem qb_address : Archive.qb.path = Data.a321201101001000.path ++ [2,2] := rfl

theorem checkR : Checked Data.R R := ⟨by decide +kernel, rfl, rfl⟩

private theorem appendWalk {x y z : Expr} {p q : List Nat}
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

theorem fromR : walk R Data.toP = some P := by decide +kernel

theorem checkP : Checked Data.P P := ⟨appendWalk checkR.path fromR, rfl, rfl⟩

theorem child (n : Nat) : Raw.fs P n = some S := rfl

theorem checkS : Checked Data.S S := by
  refine ⟨appendWalk checkP.path ?_, rfl, rfl⟩
  rw [walk, if_neg (by decide), child, Option.bind_some, walk]

theorem generated : Generated qb ∧ Generated e321201101001000 ∧ Generated e32120110100 ∧
    Generated e32120110 ∧ Generated S ∧ Generated P ∧ Generated R ∧ Generated restartPair :=
  ⟨checkQb.generated, check321201101001000.generated, check32120110100.generated,
   check32120110.generated, checkS.generated, checkP.generated, checkR.generated,
   checkRestartPair.generated⟩

theorem ascending : ExprLt qb e321201101001000 ∧ ExprLt e321201101001000 e32120110100 ∧
    ExprLt e32120110100 e32120110 ∧ ExprLt e32120110 S ∧ ExprLt S P ∧ ExprLt P R ∧
    ExprLt R restartPair := by
  unfold ExprLt
  decide +kernel

/- A final empty column adds exactly one point to the strict initial segment. -/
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

theorem belowP (x : Expr) : ExprLt x P ↔ ExprLt x S ∨ x = S := by
  constructor
  · unfold ExprLt TBMS.Native.cmp P
    rw [expr_comparators, Expr.columns, ← cmp_eq_iff x S, TBMS.Native.cmp, expr_comparators]
    exact lexLast
  · rintro (h | rfl)
    · exact _root_.trans h (prefix_lt_snoc S .nil)
    · exact prefix_lt_snoc S .nil

/-- Only the closed generated segment through P is needed for the order ranks. -/
abbrev ThroughP := {x : Expr // Generated x ∧ (ExprLt x P ∨ x = P)}

def before (x y : ThroughP) := ExprLt x.val y.val

def atS : ThroughP := ⟨S, checkS.generated, .inl (prefix_lt_snoc S .nil)⟩
def atP : ThroughP := ⟨P, checkP.generated, .inr rfl⟩

theorem rankP [IsWellOrder ThroughP before] :
    Ordinal.typein before atP = Ordinal.typein before atS + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_iff.mpr ((Ordinal.typein_lt_typein before).mpr
    (show before atS atP from prefix_lt_snoc S .nil)))
  apply le_of_forall_lt
  intro t h
  obtain ⟨x, rfl⟩ := Ordinal.typein_surj before (h.trans (Ordinal.typein_lt_type before atP))
  rcases (belowP x.val).mp ((Ordinal.typein_lt_typein before).mp h) with lt | eq
  · exact ((Ordinal.typein_lt_typein before).mpr (show before x atS from lt)).trans
      (Order.lt_succ _)
  · rw [show x = atS from Subtype.ext eq]
    exact Order.lt_succ _

/-- Expansion-tree ranks use accessibility instead of the lexicographic well-order. -/
theorem treeRankP (h : Acc Raw.Step P) :
    h.rank = (h.inv (show Raw.Step S P from ⟨by decide, 0, child 0⟩)).rank + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_iff.mpr (h.rank_lt_of_rel
    (show Raw.Step S P from ⟨by decide, 0, child 0⟩)))
  rw [h.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨x, _, n, e⟩
  rw [child] at e
  obtain rfl := Option.some.inj e
  exact le_rfl

#print axioms check32120110
#print axioms check32120110100
#print axioms check321201101001000
#print axioms qb_address
#print axioms checkR
#print axioms fromR
#print axioms checkP
#print axioms child
#print axioms checkS
#print axioms generated
#print axioms ascending
#print axioms belowP
#print axioms rankP
#print axioms treeRankP
end KCheck.UnderK
