import R5ZHZYRawDomain
import R5ZHZYRawFront
import R5ZHZYRawLayout
/-! 沿用反例列的母词、消歧码、真实低槽排名及积图，不改变扫描输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent R5WModelReview
open R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover R5ZHZYFront
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d t : Num V → Num V}
local notation "H₀" => M.toHeadData

def Funded (X : Front M R k) (ok : ∀ i, (R5ZHZYScr.screen (k+1) b).pass (Tests V) (X.d i)) :=
  ∃ pi, ∃ p : R5ZHZYL.Prices (M := M) X.audit (quota X ok) pi,
    let L := R5ZHZYLayout.layout X.audit (quota X ok) pi p.1.read X.gl
    let B := assemble X ok pi p L
    Nonempty (Priced B) ∧ ∃ D : Clock B, ∃ z, RawData D z ∧ (Middle B → R5ZHZYPanel.Finish D z)

theorem front (X : Front M R k) (chosen : Chosen X.toBasis)
    (ev : Local.Eval H₀ {Local.old} mark X.p.code)
    (ok : ∀ i, (R5ZHZYScr.screen (k+1) b).pass (Tests V) (X.d i)) : Funded X ok := by
  obtain ⟨pi,p,r⟩ := prices X chosen ok
  refine ⟨pi,p,?_⟩
  intro L B
  obtain ⟨q⟩ := r L
  obtain ⟨D,h,g⟩ := named B (Classical.choice (R5ZHZYLayout.grid X.gl)) (fun _ => rfl)
  obtain ⟨z,r⟩ := actual ev q h g
  exact ⟨⟨q⟩,D,z,r,of_image h (sales q g)⟩

theorem column (gl : Bare.Global H₀ (k+2)) (names : BareRun.Named H₀)
    (col : Column R H₀ decoder tests d t)
    (h : let A := R.toRaw; letI := numOrder H₀; KeyDecode.Numbers A) (mix : NatPlus.Mixed H₀ R.toRaw)
    (pass : ∀ i, (R5ZHZYScr.screen (k+1) b).pass (Tests V) (d i)) :
    ∃ X : Base M R k, X.d = d ∧ X.t = t ∧ X.names = names ∧ Chosen X ∧
      Local.Eval H₀ {Local.old} mark X.p.code ∧ R5ZHZYFront.Selected X ∧
      (let h₁ := X.pre.h; let J := X.pre.D; let A := R.toRaw; letI := numOrder H₀; letI := numBot (H := H₀) h₁;
       J.shift = (PA.numbers A).plus) ∧
      ∃ ok : ∀ i, (R5ZHZYScr.screen (k+1) b).pass (Tests V) (X.d i),
      ∀ Y : Mid X.pre.pick, Funded (Request.mk X Y) ok := by
  obtain ⟨X,e,r,n,c,v,s,shift⟩ := prepare gl names col h mix
  have ok : ∀ i, (R5ZHZYScr.screen (k+1) b).pass (Tests V) (X.d i) := by rw [e];exact pass
  exact ⟨X,e,r,n,c,v,selected X v s,shift,ok,fun Y => front (Request.mk X Y) c v ok⟩
end
end R5ZHZYRaw
