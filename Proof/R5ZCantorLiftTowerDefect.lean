import R5ZCantorLiftTowerSchedule
/-! A specific obstruction left by every failure of equality of ranks. -/
set_option autoImplicit false
set_option maxHeartbeats 7300000
namespace R5ZTowerChallenge
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYScan R5ZHZYScan.Times R5ZHZYFront
open R5ZHZYCore (Clock Middle RawData)
open R5ZHZYPanel (Finish)
open R5ZFullPairRank (target)
open R5ZYLiftPosition (b)
noncomputable section
variable {k j : ℕ}
namespace Challenge
variable {C : Challenge k j}
local notation "H₀" => C.M.toHeadData
local instance : LinearOrder (Num C.V) := numOrder H₀
local instance : Zero (Num C.V) := C.zero

namespace PoolData
variable (A : C.PoolData)

def Certificate (a : Mid A.X.pre.pick) :=
  ∃ D : Clock (A.table a), ∃ z : Old C.V, RawData D z ∧ Finish D z

theorem mismatch (a : Mid A.X.pre.pick) (p : A.Certificate a) :
    let B := A.table a
    ∃ W, Plan.Visible B.layout.events W ∧ (∀ e, e ≤ middle B.code → W e = B.plan.next W e) ∧
      (W (middle B.code)).take ≠ a.chosen ∧
      (W (middle B.code)).take = (A.X.pre.middle (readBare B.code W)).take := by
  obtain ⟨D,z,r,t⟩ := p
  obtain ⟨_,_,_,_,v,f,_⟩ := R5ZHZYCore.front C.M C.global r
  refine ⟨_,v,f,fun m => A.obstruction a r t (R5ZHZYCore.middle_of_front v f m),?_⟩
  rw [f _ le_rfl,middle_eq _ _ (f _ (fm _).le),(A.data a).2.2.1]
  rfl

abbrev selected := R5ZHZYFront.Selected A.X
abbrev missing := ∀ a, A.Certificate a → ¬ Middle (A.table a)
abbrev matchable := ∃ a, A.Certificate a ∧ Middle (A.table a)
end PoolData
end Challenge

theorem defect (h : ¬ R5Translator.EqualRank (b (k+2)) (target k true)) :
    ∃ i, ∀ j ≥ i, ∃ C : Challenge k j, ∃ A : C.PoolData,
      A.selected ∧ A.missing := by
  obtain ⟨i,f⟩ := challenges h
  refine ⟨i,fun j l => ?_⟩
  obtain ⟨C⟩ := f j l
  obtain ⟨A⟩ := C.start
  refine ⟨C,A,A.initial,?_⟩
  rintro a ⟨D,z,r,p⟩
  exact A.obstruction a r p

theorem recover_at_middle (ok : ∀ i, ∃ j ≥ i, ∀ (C : Challenge k j) (A : C.PoolData),
      A.selected → A.matchable) :
    R5Translator.EqualRank (b (k+2)) (target k true) := by
  by_contra h
  obtain ⟨i,f⟩ := defect h
  obtain ⟨j,l,p⟩ := ok i
  obtain ⟨C,A,s,g⟩ := f j l
  obtain ⟨a,u,v⟩ := p C A s
  exact g a u v
end
end R5ZTowerChallenge
