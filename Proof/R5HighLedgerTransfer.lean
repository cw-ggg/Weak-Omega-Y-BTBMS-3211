import R5HighLedgerStd

/-! 把标准测试的账本语义传到同一终词的内部可见栈。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighLedger
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA R5HighUp R5WCode R5WInternal
noncomputable section
variable {d K n : ℕ} (D : Decoder d)

theorem bridge (K n : ℕ) : ∃ t : ℕ, checked (K+1) n t ∧
    ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W) (x : N),
      W t x x ↔ (W (R5HighCheck.t K n) x x → Audit R D (K+1) (n+1) x) := by
  have bit := call_pr _ (R5HighCheck.program K n).bounded Raw.PR.id.left Raw.PR.id.left
  obtain ⟨c,_,spec⟩ := bit.imp ((audit_pr D (K+1) (n+1)).pre Raw.PR.id.left)
  have law {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W) (x : N) :
      W (indexOf c) x x ↔ (W (R5HighCheck.t K n) x x → Audit R D (K+1) (n+1) x) := by
    rw [R.test]
    have p := spec R (R.pair x x)
    simp only [R.left_pair] at p
    exact p
  refine ⟨_,?_,law⟩
  intro x _
  apply (law StdM _).mpr
  intro ok
  exact audit_std D (BTBMS.Closure.std_inL x.property) ((R5HighCheck.spec K n _).mp ok)

variable {B : HeadClock.OldDef.Base} [LinearOrder (Num B.V)] [Zero (Num B.V)]
  (R : RawModel (Tests B.V)) (names : BareRun.Named B.H) (h : Checks B (K+1) n)
include names h

theorem terminal {x : Num B.V} (e : R5HighUp.terminal (K+1) n (Eliminate.relation B.H) x) :
    Audit R D (K+1) (n+1) x := by
  obtain ⟨t,ok,law⟩ := bridge D K n
  exact (law R x).mp ((names.ok _ _ _).mp (h t ok x e))
    ((names.ok _ _ _).mp (R5HighCheck.terminal h e))

open R5WFreeze (phys row Load address_eq)
open R5WPrices (baseAt col)

theorem atAddress {z : Num B.V} (v : R5WCrossStep.Valid R z)
    (e : R5HighUp.terminal (K+1) n (Tests B.V) (R.left z)) :
    Line R D (K+1) (n+1) (phys R z) (row R z) := by
  have eq : Eliminate.relation B.H = Tests B.V :=
    funext fun j => funext fun i => funext fun y => propext (names.ok j i y)
  exact (terminal D R names h (x := R.left z) (by rw [eq]; exact e)).atAddress v

theorem loaded {z : Num B.V} {x f : Old B.V} (load : Load R B.H x z f)
    (v : R5WCrossStep.Valid R z) (e : R5HighUp.terminal (K+1) n (Tests B.V) (R.left z)) :
    Line R D (K+1) (n+1) (baseAt R B.H x) (col R B.H x) := by
  rw [baseAt,col,address_eq R load]
  exact atAddress D R names h v e
end
end R5HighLedger
