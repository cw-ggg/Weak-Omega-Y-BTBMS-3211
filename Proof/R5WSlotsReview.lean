import R5WSlotsReviewScope
/-! 逐槽极小性与具体反例。以原程序接到严格前段同构。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WSlotsReview
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WJoin R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (i : Fin (n+1))
open R5WLetterMin R5WFreeze
open R5WGoodPart (Used)
local notation "H₀" => M.toHeadData

/-- 同一实际旧集内的严格降列与最小前缀列。两条列都能以任一合法字母码读成旧图。 -/
def Failure := ∃ c, Used X.audit i c ∧ ∃ s : Old V,
  (∀ z, Mem (part V) z s → ∃ a, Used X.audit i a ∧ a ≤ c ∧ X.letters.code a = z) ∧
  ∃ v w : Num V → X.C,
    (∀ b : R5WPrices.Letters X.P X.trim.alpha,
      Admissible H₀ (b.code ∘ v) ∧ Admissible H₀ (b.code ∘ w)) ∧
    (∀ k, Member X s (v k)) ∧ (∀ j k, smallLt H₀ j k → v k < v j) ∧
    (∀ k, Front X s (w k) k) ∧
    (∀ k l j, k ≤ l → j < k → X.trim.decode (w k) j = X.trim.decode (w l) j) ∧
    (∀ k j, j < k → X.trim.decode (w k) j ≠ ⊥) ∧
    (∀ a, Member X s a → ∃ t, ∀ k, t < k → w k < a) ∧
    ∀ b, ∃ t, ∀ k, t < k → ∀ l, Supports X i (w k) l →
      b < l ∧ X.key (X.u l) < X.key (X.u b) ∧ X.r.rank (X.u b) < X.r.rank (X.u l)

theorem failure_iff : Failure X i ↔ ¬ X.Least i := by
  constructor
  · rintro ⟨_,_,s,sub,v,_,g,m,l,_⟩ h
    refine X.no_letters i h v (g X.letters).1 l ?_
    intro j
    obtain ⟨a,u,_,e⟩ := sub _ (m j)
    rwa [← X.letters.inj e]
  intro fail
  unfold Request.Least at fail
  simp only [not_forall] at fail
  obtain ⟨c,hc,s,sub,ne,h⟩ := fail
  have all : Actual X i s := by
    intro z m
    obtain ⟨a,p,_,e⟩ := sub _ m
    exact ⟨a,p,e⟩
  obtain ⟨v,g,m,l⟩ := descend X i s all ne h
  obtain ⟨w,r,f,t⟩ := branch X i s all ne h
  exact ⟨c,hc,s,sub,v,w,fun b => ⟨recode X i _ b v (fun j => actual_of X i s all (m j)) g,
    recode X i _ b w (fun j => actual_of X i s all (f j).1) r⟩,m,l,f,t⟩

def Pure (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (Y : Request M R D (ExtraCheck Q) R.toRaw),
      ∀ j, Y.Least j

theorem inputs_iff : R5WLate.Inputs D Q ↔ Pure D Q := by
  constructor
  · intro h U V M _ R Y
    letI := numOrder M.toHeadData
    exact (remaining Y).mp (h V M R Y)
  intro h U V M _ R Y
  letI := numOrder M.toHeadData
  exact (remaining Y).mpr (h V M R Y)

theorem cofinal (data : ∀ b, ∃ n, b ≤ n ∧ ∃ Q : Extra n, Pure (Program Q) Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WLate.cofinal
  intro b
  obtain ⟨n,l,Q,h⟩ := data b
  exact ⟨n,l,Q,inputs_iff.mpr h⟩

def Bad (D : Decoder n) (Q : Extra n) :=
  ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∃ (_ : Zero (Num V)) (R : RawModel (Tests V)) (Y : Request M R D (ExtraCheck Q) R.toRaw),
      Live Y ∧ ∃ i, Failure Y i

theorem bad_iff (Q : Extra n) : Bad (Program Q) Q ↔ ¬ (Program Q).SafeWords (n+1) := by
  rw [fixed_iff]
  constructor
  · rintro ⟨U,V,M,_,R,Y,live,i,f⟩ g
    letI := numOrder M.toHeadData
    exact (failure_iff Y i).mp f (g V M R Y live i)
  intro fail
  by_contra no
  apply fail
  intro U V M z R Y live i
  letI := numOrder M.toHeadData
  by_contra l
  exact no ⟨U,V,M,z,R,Y,live,i,(failure_iff Y i).mpr l⟩

theorem cofinal_no_bad (data : ∀ b, ∃ n, b ≤ n ∧ ∃ Q : Extra n, ¬ Bad (Program Q) Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WCode.iso_cofinal
  intro b
  obtain ⟨n,l,Q,h⟩ := data b
  have sf : (Program Q).SafeWords (n+1) := by
    by_contra f
    exact h ((bad_iff Q).mpr f)
  exact ⟨n,n+1,l,Program Q,@sf⟩

/-- 终点若失败，某层以后每个附加检查均有实际带种子请求和具体坏槽。 -/
theorem eventual (fail : ¬ Nonempty (R5Local.belowF ≃r Before)) :
    ∃ b, ∀ n, b ≤ n → ∀ Q : Extra n, Bad (Program Q) Q := by
  by_contra h
  push Not at h
  exact fail (cofinal_no_bad h)

/-- 只要全称请求失败，就有一个并不下降的源列也见证失败。 -/
theorem nonfall_failure (Q : Extra n) : ¬ Pure (Program Q) Q ↔
    ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
      letI := numOrder M.toHeadData
      ∃ (_ : Zero (Num V)) (R : RawModel (Tests V)) (Y : Request M R (Program Q) (ExtraCheck Q) R.toRaw),
        ¬ Fall Y ∧ ∃ i, Failure Y i := by
  constructor
  · intro h
    by_contra no
    obtain ⟨_,_,_,ver⟩ := (R5WJoin.available n (ExtraCheck Q)).choose_spec
    apply h
    apply inputs_iff.mp
    apply (nonfall_iff ver).mpr
    intro U V M z R Y nf i
    letI := numOrder M.toHeadData
    by_contra l
    exact no ⟨U,V,M,z,R,Y,nf,i,(failure_iff Y i).mpr l⟩
  rintro ⟨U,V,M,_,R,Y,_,i,f⟩ h
  letI := numOrder M.toHeadData
  exact (failure_iff Y i).mp f (h V M R Y i)
end
end R5WSlotsReview
