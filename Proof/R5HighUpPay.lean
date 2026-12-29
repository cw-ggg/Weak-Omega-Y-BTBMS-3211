import R5HighUpTrace
import R5HighPayEnd

/-! 由固定表的逻辑可读性给出贪心运行与极限图取迹。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighPay.Case
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA.Second
open HeadClock R5WDescent R5HighCuts R5WChoose R4Forest
open R5HighFuse (Trace Pairs)
open R5HighUp (Expressed)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {K n : ℕ} {P : R5HighAux.Old.Tables K (n+6)} (X : Case P)
  {E L J : Type} [LinearOrder E] [LinearOrder L]

theorem trace {Q : Old X.B.V → Prop} (q : Expressed (X.rows X.z) Q) (a : Old X.B.V) : Trace a Q :=
  R5HighUp.trace X.ready X.storage (X.equations X.z) q a

variable (A : Inputs X.B.H) (F : E → Fibre X.B.H L J)

omit [LinearOrder E] in
theorem choices :
    letI := numOrder X.B.H
    letI := numBot (H := X.B.H) A.h
    (∀ e a, (∃ v, (F e).candidate A.D a v) →
      Expressed (X.rows X.z) (Pairs X.B.H ((greedy A.D A.p (F e) a).Reach X.B.H A.A))) →
    ChoiceTrace A F := by
  letI := numOrder X.B.H
  letI := numBot (H := X.B.H) A.h
  exact fun h e a v => X.trace (h e a v)

theorem windows (β : E → Label X.B.H) :
    letI := numOrder X.B.H
    letI := numBot (H := X.B.H) A.h
    (∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
      (∀ g, g < t → ∃ v, (F g).candidate A.D (β g) v) →
      Expressed (X.rows X.z) (Pairs X.B.H (fun i y => ∃ u : Set.Iio t,
        ∀ g : Set.Iio t, u ≤ g → (greedy A.D A.p (F g.val) (β g.val)).Reach X.B.H A.A i y))) →
    WindowTrace A F β := by
  letI := numOrder X.B.H
  letI := numBot (H := X.B.H) A.h
  exact fun h t ne many v => X.trace (h t ne many v)

end R5HighPay.Case
