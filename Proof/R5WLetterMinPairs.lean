import R5WLetterMinGraph

/-! 允许无界长度的子族。只检查同一前缀中序值更小而先序词更长的对。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterMin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys Classical
open HeadClock R5WDescent R5WPrices R5WChanges R5WJoin
open R5WGoodPart (Used)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {H : HeadData V} {R : RawModel (Tests V)} {n : ℕ} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n} (X : Request M R D Q A₀)
  (i : Fin (n+1))
  (s : Old V)

def Longer (d e : X.C) := ∃ t, X.trim.decode d t = ⊥ ∧ X.trim.decode e t ≠ ⊥

/-- 只对同前缀内长度逆转的对检查闭母支撑，不要求其余字母有统一界。
前缀长固定在旧集上，所用闭母界可随较大的字母改变。 -/
def Pairs (k : Num V) := ∀ d, Member X s d → ∃ b, ∀ e, Member X s e → e < d →
  (∀ j < k, X.trim.decode e j = X.trim.decode d j) → Longer X d e →
  ∃ l, Supports X i e l ∧ X.r.rank (X.u l) ≤ X.r.rank (X.u b)

theorem least_pairs (all : Actual X i s) (ne : ∃ z, Mem (part V) z s)
    {k : Num V} (test : Pairs X i s k) : Minimum X s := by
  obtain ⟨d,m,q⟩ := prefix_min X i s all ne k
  obtain ⟨b,f⟩ := test d m
  obtain ⟨a,t⟩ := supported X i (actual_of X i s all m)
  obtain ⟨u,r⟩ := support_bound X i (max a b)
  have length := r d a t (le_max_left _ _)
  refine least_of_coinitial X i s all ne (k := u) ?_
  intro e h
  rcases le_or_gt d e with l|l
  · exact ⟨d,m,l,length⟩
  refine ⟨e,h,le_rfl,fun j g => ?_⟩
  by_contra y
  obtain ⟨v,w,p⟩ := f e h l (q e h l) ⟨j,length j g,y⟩
  have le : v ≤ b := le_of_not_gt fun z => (mother_strict X z).2.not_ge p
  exact y (r e v w (le.trans (le_max_right _ _)) j g)

/-- 特别地，若同前缀内所有成员按延长关系可比，则不需要任何支撑界。 -/
theorem least_extensions (all : Actual X i s) (ne : ∃ z, Mem (part V) z s) {k : Num V}
    (test : ∀ d e, Member X s d → Member X s e →
      (∀ j < k, X.trim.decode e j = X.trim.decode d j) →
      ∀ j, X.trim.decode d j ≠ ⊥ → X.trim.decode e j ≠ ⊥ → X.trim.decode d j = X.trim.decode e j) :
    Minimum X s := by
  refine least_pairs X i s all ne (k := k) ?_
  intro d m
  refine ⟨R.zero,?_⟩
  rintro e h l a ⟨j,stop,go⟩
  obtain ⟨t,_,lt⟩ := earlier X i (actual_of X i s all h) (actual_of X i s all m) l
  have atD := ne_bot_of_gt lt
  have atE : X.trim.decode e t ≠ ⊥ := by
    have before : t < j := lt_of_not_ge fun g => atD (bottom_after X i (actual_of X i s all m) stop t g)
    exact fun v => go (bottom_after X i (actual_of X i s all h) v j before.le)
  exact (lt.ne (test d e m h a t atD atE).symm).elim
end
end R5WLetterMin
