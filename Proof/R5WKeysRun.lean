import R5WKeysSelected
import R5WFreeze
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
open R5WChart (Event Scan)
open R5WInternal R5WHistory R5KProgram
variable {n m : ℕ} {M : Thin.Model true (n+1) V} {D : R5WCode.Decoder m}
  {T : BitTest (good m)} {Q : Extra m} {F : Raw (Tests V)} {f : Num V → Num V}

theorem paidFirst (names : BareRun.Named M.toHeadData) (cert : Certified D T)
    (ok : Verified D (paidChecks D Q)) (ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f))
    (mark : ∀ i, Marked R D (f i)) (fall : ∀ i j, i < j → Earlier R (f j) (f i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers F) (mix : NatPlus.Mixed M.toHeadData F) :
    let H := M.toHeadData
    Checked R D ∧ R5WPrices.Sound R D ∧ (∃ t, Book R H D (paidChecks D Q) f t) ∧ Source R D f ∧
      R5WMixed.RowLaws R D f ∧ (∀ i, Profile R (f i)) ∧ (∀ i, Q.check R (f i)) ∧
      ∃ u, Seed R H D u ∧ Admissible H u ∧ (∀ i, R5WBlocks.member H R f (u i)) := by
  obtain ⟨b,book,src,law,extra,z⟩ := R5WKeys.first R names cert ok ad mark fall h mix
  exact ⟨b,R5WPrices.sound D R names ad fall b (fun i => (extra i).1),book,src,law,
    fun i => (extra i).2.1,fun i => (extra i).2.2,z⟩

open R5WPrices (Trim pureZero Letters restrictText)

theorem priced (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData) (s : R5WPrices.Sound R D) :
    ∃ (A B C K : Type) (_ : LinearOrder A) (_ : LinearOrder B) (_ : LinearOrder C) (_ : LinearOrder K)
      (d : TextOrder R M.toHeadData A) (P : Parts M.toHeadData A B) (k : Keys V K) (p : Ranking M.toHeadData)
      (t : Trim d (pureZero s names) C), Complete R d P ∧ Reads R P k ∧ Nonempty (Letters P t.alpha) ∧
        Safe.LocalKey M.toHeadData k ∧ OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y) := by
  obtain ⟨A,l,⟨d⟩⟩ := order R names
  obtain ⟨B,b,P,c⟩ := parts R names (restrictText d)
  obtain ⟨K,o,k,r⟩ := build R names P
  obtain ⟨p,priority⟩ := Safe.priority R M names
  obtain ⟨C,u,t,w⟩ := R5WPrices.alphabet M names (restrictText d) s P c (R5WPrices.onto d)
  exact ⟨_,B,C,K,_,b,u,o,restrictText d,P,k,p,t,c,r,w,localKey names r,priority⟩
end
end R5WKeys
