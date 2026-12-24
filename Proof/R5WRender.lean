import R5WRenderActual
import R5WKeysRun
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges R5WFreeze R5WLogic Classical
open R5WInternal R5WCode R5WHistory R5KProgram R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {n : Nat} {D : Decoder n} {E : BitTest (good n)} {W : Extra n}

abbrev paidChecks (D : Decoder n) (W : Extra n := R5WSiblings.unitCheck n) :=
  checks D ((R5WPrices.extra D).and ((R5WKeys.profile n).and W))

theorem paidJoint (cert : Certified D E) (l : D.Linear) (W : Extra n := R5WSiblings.unitCheck n) :
    ∃ D' : Decoder n, Certified D' E ∧ D'.Linear ∧ Verified D' (paidChecks D' W) ∧
      D'.output = D.output ∧ D'.audit = D.audit ∧ D'.compare = D.compare ∧
      ∀ k, D.SafeWords k → D'.SafeWords k := by
  obtain ⟨D',u,v,w,o,a,b,t⟩ := joint cert l ((R5WPrices.extra D).and ((R5WKeys.profile n).and W))
  refine ⟨D',u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,(R5WPrices.congruent B D b _).mpr κ,τ⟩

variable (R : RawModel (Tests V)) {M : Thin.Model true (n+1) V} {F : Raw (Tests V)} {f : Num V → Num V}

theorem paidFirst (names : BareRun.Named M.toHeadData) (cert : Certified D E)
    (ok : Verified D (paidChecks D W)) (ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f))
    (mark : ∀ i, Marked R D (f i)) (fall : ∀ i j, i < j → Earlier R (f j) (f i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers F) (mix : NatPlus.Mixed M.toHeadData F) :
    let H := M.toHeadData
    R5WKeys.Checked R D ∧ R5WPrices.Sound R D ∧ (∃ t, Book R H D (paidChecks D W) f t) ∧ Source R D f ∧
      R5WMixed.RowLaws R D f ∧ (∀ i, R5WKeys.Profile R (f i)) ∧ (∀ i, W.check R (f i)) ∧
      ∃ u, Seed R H D u ∧ Admissible H u ∧ (∀ i, R5WBlocks.member H R f (u i)) := by
  obtain ⟨b,book,src,law,extra,z⟩ := R5WKeys.first R names cert ok ad mark fall h mix
  have q (i) := (extra i).2.2.2.2
  exact ⟨b,R5WPrices.sound D R names ad fall b (fun i => (q i).1),book,src,law,
    fun i => (q i).2.1,fun i => (q i).2.2,z⟩

open R5WPrices (Trim pureZero Letters)
open Bare.Endpoint.Local R4Forest R5WChoose

theorem priced (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData) (w : R5WPrices.Sound R D) :
    ∃ (A B C K : Type) (_ : LinearOrder A) (_ : LinearOrder B) (_ : LinearOrder C) (_ : LinearOrder K)
      (d : R5WKeys.TextOrder R M.toHeadData A) (P : R5WKeys.Parts M.toHeadData A B)
      (s : Scale R d K) (k : Keys V (WithBot K)) (p : Ranking M.toHeadData)
      (t : Trim d (pureZero w names) C), R5WKeys.Complete R d P ∧ R5WKeys.Reads R P k ∧
      (∀ x i, k.value x i = ↑(s.value (x,.cut i))) ∧ t.alpha.cap 0 = R5WKeys.bare R d ∧
      Nonempty (Letters P t.alpha) ∧ Safe.LocalKey M.toHeadData k ∧
        OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y) := by
  obtain ⟨A,B,C,_,a,b,c,_,d,P,_,p,t,top,_,letters,_,sq⟩ := R5WKeys.priced R M names w
  obtain ⟨K,o,⟨s⟩⟩ := scale R d names
  obtain ⟨k,r,value,key⟩ := keys top s names
  exact ⟨A,B,C,K,a,b,c,o,d,P,s,k,p,t,top,r,value,congrFun t.cap_eq 0,letters,key,sq⟩
end
end R5WRender
