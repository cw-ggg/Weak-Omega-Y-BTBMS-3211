import R5ZSelfPeakSource
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfPeak
open OneY.PairPTO Score

structure Roof (A : Scores) (H : ℕ → Prop) (n a t : ℕ) : Prop where
  closed : ∀ ⦃p v⦄, a < p → p ≤ t → t < v → v < n → A 0 p v = 0
  active : ∀ ⦃v⦄, a < v → v ≤ t → A 1 a a ≤ A 1 a v → A 1 v v = A 1 a a + 1 ∧ H v

structure Guard (A : Scores) (H : ℕ → Prop) (n : ℕ) : Prop where
  valid : A.Valid 3 n
  floor : ∀ ⦃p v⦄, p < v → v < n → 0 < A 1 p v → 2 ≤ A 0 p p
  top : ∀ ⦃a y⦄, a < y → y < n → 0 < A 2 a y →
    A 2 a y = 1 ∧ ¬ H a ∧ (∀ p, a < p → p < y → A 0 p y = 0) ∧
    (∀ v, y < v → v < n → A 0 y v ≤ 1) ∧ ∃ t, y ≤ t ∧ t < n ∧ Roof A H n a t

variable {A : Scores} {H : ℕ → Prop} {x c k d a t i p y v n : ℕ}
namespace Guard

theorem D (g : Guard A H n) : (A 0).Valid n := g.valid.layer (by decide)
theorem M (g : Guard A H n) : (A 1).Valid n := g.valid.layer (by decide)

theorem base (g : Guard A H n) (l : a < y) (b : y < n) (h : 0 < A 2 a y) :
    A 1 a y = A 1 a a := g.valid.lower (by decide : 1 < 2) (by decide) l b h

theorem cap (g : Guard A H n) (l : a < y) (b : y < n) (h : 0 < A 2 a y) :
    A 1 y y = A 1 a a + 1 ∧ H y := by
  obtain ⟨_,_,_,_,_,e,_,r⟩ := g.top l b h
  exact r.active l e (g.base l b h).ge

theorem roof (g : Guard A H (x+1)) (l : c < x) (h : 0 < A 2 c x) (b : c < v)
    (u : v ≤ x) (f : A 1 c c ≤ A 1 c v) : A 1 v v = A 1 c c + 1 ∧ H v := by
  obtain ⟨_,_,_,_,t,e,_,r⟩ := g.top l (Nat.lt_succ_self _) h
  exact r.active b (u.trans e) f
end Guard

structure Pay (A : Scores) (H : ℕ → Prop) (x c k d : ℕ) : Prop extends Guard A H (x+1) where
  left : c < x
  level : k ≤ 2
  paid : d+1 ≤ A k c x

def mark (H : ℕ → Prop) (c x v : ℕ) : Prop := if v < x then H v else H (v-(x-c))
namespace Pay
variable (P : Pay A H x c k d)
local notation "B" => (Scores.copy A c x k d)
local notation "F" => (mark H c x)
local notation "L" => (x-c)
include P
theorem validB : Scores.Valid B 3 (x+L+1) := by
  rw [show x+L+1 = x+1+L by omega]
  exact P.valid.copy P.left (Nat.lt_succ_self _) (Nat.lt_succ_of_le P.level) P.paid

theorem large (h : 0 < k) : 2 ≤ A 0 c c := by
  apply P.floor P.left (Nat.lt_succ_self _)
  rcases (show 1 ≤ k from h).eq_or_lt with e|l
  · rw [e];have := P.paid;omega
  rw [P.valid.lower l (Nat.lt_succ_of_le P.level) P.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt P.paid)]
  exact P.M.diag (by have := P.left;omega)

theorem same (h : c ≤ p) (l : p ≤ v) : B i (p+L) (v+L) = updated (A i) c x k i p v := by
  have := P.left
  simp only [Scores.copy,Score.copy,if_neg (show ¬ v+L < x by omega),if_neg (show ¬ p+L < c by omega),
    if_neg (show ¬ p+L < x by omega),Nat.add_sub_cancel]

theorem diag (h : c ≤ v) : B i (v+L) (v+L) = updated (A i) c x k i v v := P.same h le_rfl

theorem before (h : p < c) (l : c ≤ v) : B i p (v+L) = A i p v := by
  have := P.left
  simp only [Scores.copy,Score.copy,if_neg (show ¬ v+L < x by omega),if_pos h,Nat.add_sub_cancel]

theorem across (h : c ≤ p) (l : p < x) (b : c ≤ v) : B i p (v+L) =
    min (min (Score.cap (A i) x k d i) (A i p x)) (updated (A i) c x k i c v) := by
  have := P.left
  simp only [Scores.copy,Score.copy,if_neg (show ¬ v+L < x by omega),if_neg h.not_gt,if_pos l,Nat.add_sub_cancel,Score.seam]

theorem topAcross (h : c ≤ p) (l : p < x) (b : c ≤ v) : B 2 p (v+L) = 0 := by
  rw [P.across h l b,Score.cap,if_neg P.level.not_gt]
  have := P.paid
  split
  · next e => rw [←e] at this;have := (P.top P.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt this)).1;omega
  omega
theorem fixed (h : v < x) : B i p v = A i p v := by have := P.left;exact copy_internal h

theorem liftD (h : c ≤ p) (l : p ≤ v) (u : A 0 p v ≤ 1) : B 0 (p+L) (v+L) = A 0 p v := by
  rw [P.same h l,updated]
  split
  · next q => have := P.large q.1.1;omega
  rfl

theorem shifted (l : c ≤ v) : F (v+L) ↔ H v := by
  have := P.left;simp [mark,show ¬v+L<x by omega]

end Pay
end R5ZSelfPeak
