import R5WPool

/-! Extract a minimal old column from the actual closed table. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WPool
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Second R5WDescent R5WSeed Function
open OmegaY.PTO.Gap Thin Reduct Classical R5KProgram R4Forest HeadClock R5WHistory R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section

theorem charge_std (y b i : Nat) : charge StdM (site StdM y b i) = len StdM y - i := by
  simp only [charge,layer,site,StdM.left_pair,StdM.right_pair]
  generalize len StdM y = t
  induction t with
  | zero => exact (remaining.init StdM i).trans (Nat.zero_sub _).symm
  | succ t ih =>
    rw [show t+1 = StdM.S t from rfl,remaining.step,ih]
    have test : remaining.sees StdM i t ↔ i ≤ t := by
      simp [Scan.sees,remaining,StdM.left_pair,StdM.right_pair]
    rw [show StdM.S = Nat.succ from rfl]
    simp only [test]
    split <;> omega

variable {U : Type} {V : Nat → U → U → Prop} {m k : Nat} {ex : Bool}
  {M : Thin.Model ex k V} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d : Num V → Num V} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}

/-- The local layer and its charge are read by old numerical graphs on the entire number sort. -/
theorem old_programs (names : BareRun.Named M.toHeadData) :
    NumGraph V (loc R) ∧ NumGraph V (fun z => charge R (loc R z)) ∧ NumGraph V (levels R) :=
  ⟨run_graph R names loc_pr,run_graph R names (charge_pr.comp loc_pr),run_graph R names levels_pr⟩

variable {A : Raw (Tests V)}

def Selected {K : Type} [LinearOrder K] (H : HeadData V) (A : Raw (Tests V))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (C : Table (Old V) Unit K (O H)) (p : Ranking H) :=
  letI := numOrder H
  letI := numBot (H := H) h
  ∃ (tails : Tails (Num V) (Old V)) (u : Num V → Old V),
    tails.admissible = Admissible H ∧ tails.shift = (PA.numbers A).plus ∧
    Best C tails p.rank () u ∧
    ∀ {L S : Type} [LinearOrder L] (F : Fibre H L S), Children H C F u →
      ∃ v, Admissible H v ∧ (∀ i, F.member (v i) ∧ F.name (v i) = ↑(zero H)) ∧ StrictAnti (F.key ∘ v)

theorem first (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (v : Verified D (checks D Q))
    (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A) :
    let H := M.toHeadData
    ∃ t, Book R H D (checks D Q) d t ∧ ∃ (K : Type) (_ : LinearOrder K)
        (key : Old V → K) (p : Ranking H), Compares H R D d key ∧ Priced H R p ∧
      Nonempty (Input H D d (pool R d H key p) p) ∧ Selected H A h (pool R d H key p) p := by
  obtain ⟨t,b,K,inst,key,p,f,g,I,_⟩ := verified_input R names c v old ok
  refine ⟨t,b,K,inst,key,p,f,g,⟨I⟩,first_bad names h mix old ?_ I⟩
  intro i j a
  exact (c.edge R ((marked c R _).mpr (ok j)) ((marked c R _).mpr (ok i))).mpr
    (fall _ _ ((congrFun (congrFun R.less _ ) _).mp ((num_lt names _ _).mpr a)))
end
end R5WPool
