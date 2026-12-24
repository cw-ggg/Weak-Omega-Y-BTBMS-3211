import R5WEarlyBare
import R5WJoin
import R5WGoodPartFirst

/-! 接合时直接消去 Early。完全沿用所选档案及付价执行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WEarly
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze R5WJoin
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀)

theorem early : X.Early :=
  ready R X.names X.ad X.k X.p X.h X.F X.adm X.priority (R5WKeys.localKey X.names X.read)

theorem active : R5WGoodPart.ActiveTest X.rows := X.active (early X)

theorem paid (p : X.PriceData) (late : X.Late p) : X.Paid := X.paid (early X) p late

theorem first (s : ∀ i, X.Slot i) : X.First := ⟨early X,s⟩

/-- 备用价格入口只在首切支持上解释兄弟行。 -/
def FirstBlocks := R5WGoodPart.LocalBlocks R X.names X.ad X.k X.p X.h X.F X.adm
  (R5WGoodPart.first_audit R X.names X.ad X.k X.p X.h X.F X.adm X.src X.pool X.cert X.profile
    X.sound X.b X.top X.trim) X.letters X.d X.key X.r

theorem price_first (s : FirstBlocks X) : Nonempty X.PriceData := by
  obtain ⟨G,o,L,c,e,⟨p⟩⟩ := R5WGoodPart.first_prices R X.names X.ad X.k X.p X.h X.F X.adm
    X.src X.pool X.cert X.profile X.sound X.b X.top X.trim X.read X.priority X.best X.letters s
  exact ⟨{ G := G, order := o, L := L, archive := c, code := e, price := p }⟩

def Remaining := ∃ b : R5WPrices.Letters X.P X.trim.alpha,
  let Y := { X with letters := b }
  (∃ s : ∀ i, Y.Slot i, Y.Late (Y.priced (first Y s)).some) ∨
  (∃ s : FirstBlocks Y, Y.Late (price_first Y s).some)

theorem resolve (v : Remaining X) : X.Paid := by
  obtain ⟨b,h⟩ := v
  rcases h with ⟨s,l⟩|⟨s,l⟩
  · exact X.resolve ⟨b,first _ s,l⟩
  exact paid ({ X with letters := b } : Request M R D Q A₀) _ l

def Inputs (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D Q R.toRaw), Remaining X

theorem localData (h : Inputs D Q) : Local D Q := by
  intro U V M _ R X
  letI := numOrder M.toHeadData
  exact resolve X (h V M R X)

theorem iso_inputs (data : ∀ b, ∃ n, b ≤ n ∧ ∃ (D : Decoder n) (E : BitTest (good n)) (Q : Extra n),
    Certified D E ∧ D.Linear ∧ Verified D (R5WJoin.checks D Q) ∧ Inputs D Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WJoin.iso
  intro b
  obtain ⟨n,l,D,E,Q,c,lin,ver,r⟩ := data b
  exact ⟨n,l,D,E,Q,c,lin,ver,localData r⟩

theorem cofinal_inputs (data : ∀ b, ∃ n, b ≤ n ∧ ∃ Q : Extra n, Inputs (program n Q) Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WJoin.cofinal
  intro b
  obtain ⟨n,l,Q,r⟩ := data b
  exact ⟨n,l,Q,localData r⟩
end
end R5WEarly
