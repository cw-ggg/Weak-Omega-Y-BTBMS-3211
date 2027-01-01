import R5ZHZYLayoutChart
/-! 用预执行自己的中切、键、名序与低槽实价构造完整的 Input。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYLayout
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister BoundedDef HullTriangle R5ZHZYScan R5WDescent
open R5ZHZYCover R5ZHZYL
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {k b : ℕ}
  (X : Request M R decoder (R5WCrossJoin.query decoder extra) k)
local notation "H₀" => M.toHeadData

include X in
theorem arithmetic : let A := R.toRaw; letI := numOrder H₀; KeyDecode.Numbers A := by
  have h := X.pre.h
  rw [R5WModelReview.raw_unique X.pre.A R.toRaw] at h
  exact h

theorem compatible :
    let shift := @R4Forest.Tails.shift _ _ (numOrder H₀) (numBot (H := H₀) X.pre.h) X.pre.D
    let T := X.closed
    let u := X.u
    let Ch := Chosen X
    let h := arithmetic X
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∃ D : R4Forest.Tails (Num V) (Old V), D.admissible = Admissible H₀ ∧ D.shift = shift ∧
      (Ch → ∀ i, T.selected D (u i)) := by
  let shift := @R4Forest.Tails.shift _ _ (numOrder H₀) (numBot (H := H₀) X.pre.h) X.pre.D
  let T := X.closed
  let u := X.u
  let Ch := Chosen X
  let Q := fun (A : Raw (Tests V)) (h : letI := numOrder H₀; KeyDecode.Numbers A) =>
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∃ D : R4Forest.Tails (Num V) (Old V), D.admissible = Admissible H₀ ∧ D.shift = shift ∧
      (Ch → ∀ i, T.selected D (u i))
  change Q R.toRaw (arithmetic X)
  have ok : Q X.pre.A X.pre.h := ⟨X.pre.D,X.pre.adm,rfl,fun c => c⟩
  have transport : ∀ (A B : Raw (Tests V)) h g, A = B → Q A h → Q B g := by
    rintro A _ h g rfl q
    exact q
  exact transport _ _ _ _ (R5WModelReview.raw_unique _ _) ok

def input (s : Price.Quota (R := R) (Y := X.rows) (F := X.trim.alpha) (P := X.P) (k+1) b)
    (pi : (Num V → WithBot X.C) → O H₀) (p : Prices (M := M) X.audit s pi) :
    Input H₀ R X.d X.u (k+1) b where
  names := X.names
  h := arithmetic X
  D := (compatible X).choose
  adm := (compatible X).choose_spec.1
  src := X.src
  checked := X.b
  sound := X.sound
  ad := X.ad
  mem := X.pool
  A := X.A
  B := X.B
  C := X.C
  K := X.K
  ord := X.ord
  P := X.P
  k := X.k
  p := X.p
  alphabet := X.trim
  complete := X.top
  read := X.read
  mid := R5WChart.pickedAt X.pre X.g
  midDef := R5WChart.chosen_def X.pre X.g
  audit := X.audit
  quota := s
  pi := pi
  low := p.2.1
  layout := layout X.audit s pi p.1.read X.gl

def actual (chosen : Chosen X)
    (bits : ∀ x : X.rows.Occ, Nonempty (Price.Digits R H₀ (k+1) b x.val.1 (R.S x.val.2))) :
    Input H₀ R X.d X.u (k+1) b :=
  let d := digits X chosen bits
  input X d.choose d.choose_spec.choose d.choose_spec.choose_spec

theorem actual_prices (chosen : Chosen X)
    (bits : ∀ x : X.rows.Occ, Nonempty (Price.Digits R H₀ (k+1) b x.val.1 (R.S x.val.2))) :
    let I := actual X chosen bits
    I.mid = R5WChart.pickedAt X.pre X.g ∧ I.Y = X.rows ∧
    Prices (M := M) I.audit I.quota I.pi := by
  exact ⟨rfl,rfl,(digits X chosen bits).choose_spec.choose_spec⟩

theorem actual_selected (chosen : Chosen X)
    (bits : ∀ x : X.rows.Occ, Nonempty (Price.Digits R H₀ (k+1) b x.val.1 (R.S x.val.2))) :
    let I := actual X chosen bits
    let h := I.h
    let D := I.D
    let T := X.closed
    let u := X.u
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∀ i, T.selected D (u i) :=
  (compatible X).choose_spec.2.2 chosen
end
end R5ZHZYLayout
