import R5WReselectBridge
import R5WReselectReviewProgram
import R5WReselectReviewStd

/-! 两个独立构造共用同一层、解码器、附加检查和每次请求选出的同一价格表。 -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselectReview
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WReselect
open R5WCrossJoin (query verify)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}

def SendAt (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (query D Q) R.toRaw),
      Paid.Send X (R5WReselect.Order.prices X).some

def BodyAt (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (query D Q) R.toRaw),
      Paid.Body X (R5WReselect.Order.prices X).some

/-- 允许随请求改选价格，两项仍须共用该价格。 -/
def JointPrice (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (query D Q) R.toRaw),
      ∃ d : X.PriceData, Paid.Send X d ∧ Paid.Body X d

theorem local_iff_parts : Local D Q ↔ SendAt D Q ∧ BodyAt D Q := by
  constructor
  · intro h
    constructor
    · intro U V M _ R X
      letI := numOrder M.toHeadData
      exact (h V M R X).send
    intro U V M _ R X
    letI := numOrder M.toHeadData
    exact (h V M R X).body
  exact fun h => assemble h.1 h.2

/-- 逆向依赖每个请求上的矛盾，并不在两份价格表之间搬运字段。 -/
theorem price_iff : Local D Q ↔ JointPrice D Q := by
  constructor
  · intro h U V M _ R X
    letI := numOrder M.toHeadData
    exact ⟨_,(Paid.parts X _).mp (h V M R X)⟩
  intro h U V M _ R X
  letI := numOrder M.toHeadData
  obtain ⟨d,s,t⟩ := h V M R X
  exact (Paid.resolve X d ⟨s,t⟩).elim

/-- `Request` 已包含可容许的旧词严格降列。安全性排除了整个请求域。 -/
theorem safe_iff_local (cert : Certified D E) (lin : D.Linear) (ver : verify D Q) :
    D.SafeWords (n+1) ↔ Local D Q := by
  refine ⟨?_,R5WReselect.safe cert lin ver⟩
  intro h U V M _ R X
  letI := numOrder M.toHeadData
  exact ((R5WInternal.safe_iff cert lin).mp h V M X.names R
    ⟨X.d,X.old,X.src.marked,X.fall⟩).elim

theorem fixed_iff (Q : Extra n) : (program n Q).SafeWords (n+1) ↔
    SendAt (program n Q) Q ∧ BodyAt (program n Q) Q := by
  obtain ⟨_,c,l,v⟩ := (R5WReselect.available n Q).choose_spec
  exact (safe_iff_local c l v).trans local_iff_parts

/-- 无界多层，每层先选附加检查，再对任意模型分别构造两项。 -/
theorem endpoint (layer : ℕ → ℕ) (unbounded : ∀ b, b ≤ layer b)
    (checks : ∀ b, Extra (layer b))
    (send : ∀ b, SendAt (program (layer b) (checks b)) (checks b))
    (body : ∀ b, BodyAt (program (layer b) (checks b)) (checks b)) :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) := by
  apply from_iso
  apply R5WReselect.cofinal
  intro b
  exact ⟨layer b,unbounded b,checks b,assemble (send b) (body b)⟩

/-- 也可使用另选的受检解码器及每个请求自行选出的一份共同价格。 -/
theorem endpoint_joint (data : ∀ b, ∃ n, b ≤ n ∧ ∃ (D : Decoder n) (E : BitTest (good n))
    (Q : Extra n), Certified D E ∧ D.Linear ∧ verify D Q ∧ JointPrice D Q) :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) := by
  apply from_iso
  apply R5WReselect.iso
  intro b
  obtain ⟨m,l,D,T,q,c,r,v,h⟩ := data b
  exact ⟨m,l,D,T,q,c,r,v,price_iff.mpr h⟩

/-- 检查可依赖基础解码器。由 `joint` 选出的同一程序同时交给两个构造。 -/
theorem endpoint_extend (layer : ℕ → ℕ) (unbounded : ∀ b, b ≤ layer b)
    (checks : ∀ b, Extra (layer b))
    (send : ∀ b, SendAt (extend (checks b)) (checks b))
    (body : ∀ b, BodyAt (extend (checks b)) (checks b)) :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) := by
  apply from_iso
  apply R5WReselect.iso
  intro b
  obtain ⟨c,l,v,_⟩ := extended (checks b)
  exact ⟨layer b,unbounded b,extend (checks b),test (layer b),checks b,c,l,v,
    assemble (send b) (body b)⟩
end
end R5WReselectReview
