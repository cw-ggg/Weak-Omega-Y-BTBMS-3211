import R5WReselectReview
import R5WReselectBodyGoal

/-! 在量化模型之前完成程序选择。两项均只在选定的请求和价格上使用一次。 -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselectReview
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WCode R5WHistory R5WReselect
open R5WCrossJoin (query)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section

def SendProof (check : ∀ {n : ℕ}, Decoder n → Extra n) :=
  ∀ {n : ℕ} (B D : Decoder n) (Q : Extra n), D.compare = B.compare →
    ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
      letI := numOrder M.toHeadData
      ∀ [Zero (Num V)] (R : RawModel (Tests V))
        (X : Request M R D (query D ((check B).and Q)) R.toRaw) (d : X.PriceData),
        Paid.Send X d

def BodyProof :=
  ∀ {n : ℕ} (D : Decoder n) (Q : Extra n),
    ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
      letI := numOrder M.toHeadData
      ∀ [Zero (Num V)] (R : RawModel (Tests V))
        (X : Request M R D (query D Q) R.toRaw) (d : X.PriceData), Paid.BodyGoal X d

theorem join (check : ∀ {n : ℕ}, Decoder n → Extra n) (send : SendProof check)
    (body : BodyProof) (tail : ∀ n, Extra n := R5WSiblings.unitCheck) :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) := by
  let q := fun n => (check (base n)).and (tail n)
  apply endpoint_extend id (fun _ => le_rfl) q
  · intro n U V M _ R X
    letI := numOrder M.toHeadData
    exact send (base n) (extend (q n)) (tail n) (compare_eq (q n)) V M R X _
  intro n U V M _ R X
  letI := numOrder M.toHeadData
  exact body (extend (q n)) (q n) V M R X _
end
end R5WReselectReview
