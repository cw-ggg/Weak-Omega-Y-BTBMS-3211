import R5WLateActual
import R5WEarly
import R5WSmallLetters

/-! 消去同次付价执行上的 Late。合并预执行与字母旧界后只剩逐槽的极小性或分块付款。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WLate
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WJoin
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀)

theorem any_price (d : X.PriceData) : X.Late d := late X d (R5WEarly.early X)

theorem paid (d : X.PriceData) : X.Paid := R5WEarly.paid X d (any_price X d)

theorem slots (s : ∀ i, X.Slot i) : X.Inputs :=
  ⟨X.letters,R5WEarly.first X s,chosen X (R5WEarly.first X s)⟩

theorem first_blocks (s : R5WEarly.FirstBlocks X) : X.Paid := paid X (R5WEarly.price_first X s).some

variable (Y : Request M R D (R5WSmallLetters.checks n Q) A₀)

def Remaining := ∃ b : R5WPrices.Letters Y.P Y.trim.alpha,
  let Z := { Y with letters := b }
  ∀ i, Z.Least i ∨ Z.Decomposition i

theorem resolve (h : Remaining Y) : R5WSmallLetters.Remaining Y := by
  obtain ⟨b,s⟩ := h
  let Z := { Y with letters := b }
  have early := R5WEarly.early Z
  exact ⟨b,early,s,chosen Z (R5WSmallLetters.first Z early s)⟩

def Inputs (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V))
      (Y : Request M R D (R5WSmallLetters.checks n Q) R.toRaw), Remaining Y

theorem cofinal (data : ∀ b, ∃ n, b ≤ n ∧ ∃ Q : Extra n,
    Inputs (program n (R5WSmallLetters.checks n Q)) Q) : Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WSmallLetters.cofinal
  intro b
  obtain ⟨n,l,Q,h⟩ := data b
  refine ⟨n,l,Q,?_⟩
  intro U V M _ R Y
  letI := numOrder M.toHeadData
  exact resolve Y (h V M R Y)
end
end R5WLate
