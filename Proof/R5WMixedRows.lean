import R5WMixedRowsJoint

/-! From a descending old input to two actual minimal bad sequences. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WMixedRows
open R5WInternal R5WCode R5WBlocks R5WBranches R5WPool R5WMixed OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R5WHistory Function R5KProgram R5WSeed R4Forest R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m n : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}
  {U : Type} {V : Nat → U → U → Prop} {ex : Bool} {M : Thin.Model ex n V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d : Num V → Num V} {A : Raw (Tests V)}

theorem first (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (w : Verified D (checks D Q)) (ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A) :
    let H := M.toHeadData
    ∃ t, Book R H D (checks D Q) d t ∧ Source R D d ∧ RowLaws R D d ∧ (∀ i, Q.check R (d i)) ∧
      ∃ (L : Type) (_ : LinearOrder L) (key : Old V → L) (p : Ranking H),
        Compares H R D d key ∧ Priced H R p ∧ Nonempty (Input H D d (pool R d H key p) p) ∧
        ∃ (K : Type) (_ : LinearOrder K) (k : Old V → K), Orders R H D d k ∧
          ∃ u, Posts R u (fibre R H u k p) ∧
            Nonempty (Comparison R D H d (pool R d H key p) (fibre R H u k p)) ∧
            Nonempty (ClosedGraph V (table R H u k p)) ∧
            (let C := pool R d H key p
             let F := fibre R H u k p
             letI := numOrder H
             letI := numBot (H := H) h
             ∃ tails : Tails (Num V) (Old V), tails.admissible = Admissible H ∧
               tails.shift = (PA.numbers A).plus ∧ Best C tails p.rank () u ∧
               ∃ v, Best F tails p.rank ↑(zero H) v) := by
  obtain ⟨t,b,L,o,key,p,f,g,I,sel⟩ := R5WPool.first R names c w ad ok fall h mix
  obtain ⟨s,v,r⟩ := R5WMixed.source R ok b
  have law := laws R names s b ad fall (fun i => (r i).1)
  exact ⟨t,b,s,law,fun i => (r i).2,L,o,key,p,f,g,I,R5WMixed.best R names s f g v law h sel⟩
end
end R5WMixedRows
