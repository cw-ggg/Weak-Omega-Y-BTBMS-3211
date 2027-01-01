import R5ZFeeBareStrict
/-! 在第一次高位失败的原生表上，直接按两裸以后的公开列读取 (10.6)、(10.7)。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q d j m v : ℕ} {H h b : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

structure HighExit (R : Receipts (Packet γ β ν)) (A : Table) (stop : ℕ → ℕ) (q d : ℕ) : Prop where
  original : PhysicalExit R A q d
  actual : PublicExit R A stop q d
  strict : ∀ ⦃m H⦄, LastPaid A q m H → 0 < H.deg → ¬ A H q (q+d) →
    R.owed q m H = R.owed (q+d) m H ∧ ∃ b T, R.owed q m H = mark m b :: T ∧
      publicDue R A stop q (q+d) < aboveLimit R.toSheet A q H b

namespace AtPrice
variable (k : AtPrice A q d j plus z C) (o : A.Ordered) (s : Anchors A) (f : First A q d j)
    (u : publicAt A q) (a : A h q (q+d)) (t : secondRow < h)
include k o s f u a t

theorem full (pay : DueOld A q (q+d) → Route booked A q (q+d)) : PhysicalExit booked A q d := by
  by_cases old : DueOld A q (q+d)
  · have route := pay old
    have hi := fun ⦃m H⦄ (p : LastPaid A q m H) y n => k.exact o s f u a t p y n route
    obtain ⟨m,H,p,n⟩ := old
    have e : face booked A q (q+d) < amount (total booked A q) ∧
        tailAt booked A q (q+d) = scan (face booked A q (q+d)) [] (total booked A q) := by
      rcases Nat.eq_zero_or_pos H.deg with l|l
      · exact low_exit f o a p l n route (k.kept o) (k.accounts o).siblings k.cap
      exact ⟨exact_less p l (hi p l n),(hi p l n).query⟩
    have due : DueOld A q (q+d) := ⟨_,_,p,n⟩
    exact ⟨e.2,iff_of_true due e.1,fun y => (y due).elim,hi⟩
  obtain ⟨e,l⟩ := ordinary_filled f o a k.prices k.cap old
  exact ⟨e.trans (scan_done l).symm,iff_of_false old l.not_gt,fun _ => e,
    fun ⦃_ _⦄ p _ n => (old ⟨_,_,p,n⟩).elim⟩

theorem highExit (w : StrongChild A plus) (pay : DueOld A q (q+d) → Route booked A q (q+d))
    (stop : ℕ → ℕ) : HighExit booked A stop q d := by
  have g := k.full o s f u a t pay
  have l := (k.accounts o).siblings
  have d0 := k.kept o
  refine ⟨g,(g.bare s o l k.cap d0 u a t).read w s o f u a t stop,?_⟩
  intro m H p y n
  have z := g.high p y n
  exact ⟨z.same,z.above s o f l k.cap d0 u a t w p y stop⟩
end AtPrice
end
end R5Z.Fee.Pieces
