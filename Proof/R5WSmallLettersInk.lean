import R5WSmallLettersBound
import R5WSmallLettersStandard

/-! 在真实日志中，旧名按其物理号保序。含内部号的符号读零名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSmallLetters
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WInternal R5WFreeze R5WChanges Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {x y : Old V} {u v w i : Num V} {j : Nat} (s : R5WPrices.Sound R D) (names : BareRun.Named H)
  (d : TextOrder R H A)

theorem nonzero_ink (t : TokenOK R H x u) (pos : zero H < ink R H x (R.right u)) :
    R.left u = R.S R.one ∧ R.right u ≤ baseAt R H x ∧ ∃ a, named R H x (R.right u) a := by
  unfold TokenOK at t
  split at t
  · rename_i tag
    have l : R.right u ≤ baseAt R H x := by
      unfold ink at pos
      split at pos
      · rename_i e
        obtain ⟨p,h,z,g,b,q⟩ := e.choose_spec
        rw [baseAt,address_eq R b,← h]
        exact (R5WBlocks.next R).mpr (b.1 p _ q).1
      exact pos.false.elim
    exact ⟨tag,l,t.resolve_left l.not_gt⟩
  exact (pos.ne (no_ink R x (.inl t)).symm).elim

theorem ink_bound (o : R5WPrices.Ordered R H x) (a : TokenOK R H x u) (b : TokenOK R H x v)
    (l : R.right u ≤ baseAt R H x → R.right u ≤ R.right v) (h : R.right v ≤ baseAt R H x) :
    ink R H x (R.right u) ≤ ink R H x (R.right v) := by
  rcases (zero_le H (ink R H x (R.right u))).eq_or_lt with e|pos
  · exact e.symm.trans_le (zero_le H _)
  obtain ⟨_,low,m,ma⟩ := nonzero_ink a pos
  rcases (l low).eq_or_lt with eq|lt
  · rw [eq]
  unfold TokenOK at b
  split at b
  · obtain ⟨n,mb⟩ := b.resolve_left h.not_gt
    have cmp := o (show used R H x (R.right u) from .inr ⟨_,ma⟩) (.inr ⟨_,mb⟩) lt
    obtain ⟨i,eq,t⟩ := ma
    obtain ⟨k,ek,w⟩ := mb
    rw [eq,ek,here R t,here R w] at cmp
    rw [ink_eq R (r := x) (v := R.right u) (a := m) ⟨i,eq.symm,t⟩,
      ink_eq R (r := x) (v := R.right v) (a := n) ⟨k,ek.symm,w⟩]
    exact (WithBot.coe_lt_coe.mp cmp).le
  exact ((R5WBlocks.zero_le R _).not_gt (lt.trans_eq b)).elim

abbrev point (R : RawModel (Tests V)) (H : HeadData V) (j : Nat) := R.S (R.S (R.S (span H j)))

include s names in
theorem pivot_eq (r : Num V) (j : Nat) : pivot R r j = point R H j := by
  rw [pivot,cap_size s names]

def markAt (R : RawModel (Tests V)) (H : HeadData V) (j : Nat) (x : Old V) (w : Num V) :=
  paint R H x w (point R H j)

include s in
theorem pure_bound (x : Old V) (j : Nat) (a : O H) :
    Below R H x (tapeCap R (baseAt R H x) j) a := by
  intro i l
  have z := cap_tokens s (baseAt R H x) R.zero j i l
  refine le_trans (b := zero H) ?_ (zero_le H _)
  unfold paint
  apply Eq.le
  apply no_ink
  rcases z with ⟨p,_⟩|⟨p,_⟩|⟨p,_⟩ <;> simp [p,R.right_pair]

include s names in
theorem dominated (shape : Shape R j (baseAt R H x) (expr R u))
    (o : R5WPrices.Ordered R H x) (log : Logged R H x u) :
    Below R H x (expr R u) (markAt R H j x (expr R u)) := by
  intro i l
  rcases shape with eq|⟨k,_,_,h,b⟩
  · rw [eq] at l ⊢
    exact pure_bound s x j _ i l
  rw [markAt,← pivot_eq s names (baseAt R H x)]
  exact ink_bound o (log i l) (log _ k) (b i l) h
end
end R5WSmallLetters
