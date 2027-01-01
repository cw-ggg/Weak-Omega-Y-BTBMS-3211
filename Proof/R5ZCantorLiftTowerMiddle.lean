import R5ZCantorLiftTowerDefect
import R5ZHZYM
import R5ZHZYRaw
/-! Choose the middle row using the very clock whose raw names are represented.
    Agreement through the middle survives all subsequent prices and layouts. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace R5ZTowerChallenge
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WRegister R5WFreeze
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYFront R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover R5ZHZYCore
open R5ZHZYM (blank grid none compatible common_middle)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {k : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  (X : Base M R k)
local notation "H₀" => M.toHeadData

theorem middle_exists (ev : Bare.Endpoint.Local.Eval H₀ {Bare.Endpoint.Local.old} mark X.p.code) :
    ∃ Y : Mid X.pre.pick,
    ∀ {m b : ℕ} (ok : ∀ i, (R5ZHZYScr.screen (m+1) b).pass (Tests V) (X.d i)),
    let A : Front M R k := ⟨X,Y⟩
    ∀ pi (p : R5ZHZYL.Prices (M:=M) A.audit (quota A ok) pi)
      (L : Layout (Price.index A.audit (quota A ok) pi)),
      Middle (assemble A ok pi p L) := by
  obtain ⟨D,z,r⟩ := R5ZHZYRaw.blank (blank X) (grid X) (fun _ => rfl) ev (none X)
  obtain ⟨_,_,T,g,v,s,q,_⟩ := R5ZHZYCore.front M X.gl r
  have e := (s _ le_rfl).trans (middle_eq (blank X) _ (s _ (fm _).le))
  rw [R5ZHZYM.start X] at e
  have w := q _ ((R5ZHZYM.range X _).mpr le_rfl)
  rw [e] at w
  let Y := X.pre.fromTrace (readBare (blank X).code (D.rows T)) g w
  refine ⟨Y,?_⟩
  intro m b ok A pi p L W a t
  have h := common_middle (compatible X Y ok pi p L) ⟨v,s⟩ ⟨a,t⟩
  exact congrArg Row.take (h.symm.trans e)
end
end R5ZTowerChallenge
