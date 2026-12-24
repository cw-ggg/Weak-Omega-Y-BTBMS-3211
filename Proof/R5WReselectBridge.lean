import R5WReselect

set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselect.Paid
open R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5KProgram R5WCode R5WHistory
open R5WFreeze (slots)
open R5WSelection (Covers refill Agree)
open R5WCrossStep (sheet)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "g₀" => Classical.choose (execute M S₀)
local notation "H₀" => M.toHeadData
local notation "last₀" => R5WChart.last Z₀
open R5WModelReview

/-- 单列出两项的类型，允许在固定程序及其同一价格档案上分别验证。 -/
abbrev Send :=
    let S := S₀
    let g := g₀
    let last := last₀
    letI := numOrder H₀
    letI := numBot (H := H₀) S.h
    let W := view V g
    let T := S.actual W
    ∀ a, S.kept W a last → ∀ u e, Adjacent u e → ∀ x, S.picked W u x →
      (T u).name x = ↑a → (∃ b, (T e).leastBad S.D b ∧ b ≤ (T e).name x) → (T e).name x < ↑a →
      ∃ z, S.picked W e z ∧ (T e).name z = (T e).name x ∧
        (T e).key x < (T e).key z ∧ (T e).size x < (T e).size z

abbrev Body :=
    let S := S₀
    let g := g₀
    let last := last₀
    let Z := X.closed
    letI := numOrder H₀
    letI := numBot (H := H₀) S.h
    let T := S.actual (view V g)
    ∀ a r, S.kept (view V g) a last → Issued H₀ a r →
      Nonempty (R5WRead.Body S.D (T S.first) (T last) Z S.slots a (Mother H₀ r))

theorem parts : Last X d ↔ Send X d ∧ Body X d :=
  ⟨fun h => ⟨h.send,h.body⟩,fun h => Last.mk h.1 h.2⟩
end
end R5WReselect.Paid

namespace R5WReselect
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}

open R5WCrossJoin (query verify)

theorem assemble
    (send : ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
      letI := numOrder M.toHeadData
      ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (query D Q) R.toRaw),
        Paid.Send X (Order.prices X).some)
    (body : ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
      letI := numOrder M.toHeadData
      ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (query D Q) R.toRaw),
        Paid.Body X (Order.prices X).some) : Local D Q := by
  intro U V M _ R X
  letI := numOrder M.toHeadData
  exact (Paid.parts X _).mpr ⟨send V M R X,body V M R X⟩

/-- 同一受检程序可另带检查，不要求解码器由默认选择算子取出。 -/
theorem iso (data : ∀ b, ∃ n, b ≤ n ∧ ∃ (D : Decoder n) (E : BitTest (good n)) (Q : Extra n),
    Certified D E ∧ D.Linear ∧ verify D Q ∧ Local D Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WCode.iso_cofinal
  intro b
  obtain ⟨n,l,D,_,_,c,lin,ver,r⟩ := data b
  exact ⟨n,n+1,l,D,safe c lin ver r⟩
end
end R5WReselect
