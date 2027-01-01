import R5ZSelfPeakRoof
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfPeak
open OneY.PairPTO Score
variable {A : Scores} {H : ℕ → Prop} {x c k d a t i p y v n : ℕ}
namespace Pay
variable (P : Pay A H x c k d)
local notation "B" => (Scores.copy A c x k d)
local notation "F" => (mark H c x)
local notation "L" => (x-c)
include P
theorem tiny (h : c ≤ y) (l : y ≤ v) (u : A 0 y v ≤ 1) : B 0 (y+L) (v+L) ≤ 1 := by
  rwa [P.liftD h l u]

theorem floorB (pv : p < v) (b : v < x+L+1) (h : 0 < B 1 p v) : 2 ≤ B 0 p p := by
  have := P.left
  rcases lt_or_ge v x with l|l
  · rw [P.fixed l] at h;rw [P.fixed (by omega)];exact P.floor pv (by omega) h
  obtain ⟨j,cj,rfl⟩ := P.split l
  rcases lt_or_ge p x with u|u
  · rw [P.fixed u]
    rcases lt_or_ge p c with e|e
    · rw [P.before e cj] at h;exact P.floor (by omega) (by omega) h
    rw [P.across e u cj] at h
    exact P.floor u (Nat.lt_succ_self _) (by omega)
  obtain ⟨q,cq,rfl⟩ := P.split u
  rw [P.same cq (by omega),updated] at h
  rw [P.diag cq]
  refine le_trans (P.floor (by omega : q < j) (by omega) ?_) updated_ge
  have := P.M.diag (by omega : c < x+1)
  split at h
  · next f => exact lt_of_lt_of_le (by assumption : 0 < A 1 c c) f.2
  exact h

theorem freezeTop (l : a < y) (b : y < x) (h : 0 < A 2 a y) :
    (∀ v, y < v → v < x+L+1 → B 0 y v ≤ 1) ∧
    ∃ t, y ≤ t ∧ t < x+L+1 ∧ Roof B F (x+L+1) a t := by
  obtain ⟨_,_,_,f,t,yt,tx,r⟩ := P.top l (by omega) h
  refine ⟨?_,P.extend r (by omega) (by omega) (fun _ _ => b) yt⟩
  intro v yv vn
  rcases lt_or_ge v x with u|u
  · rw [P.fixed u];exact f v yv (by omega)
  obtain ⟨j,cj,rfl⟩ := P.split u
  rcases lt_or_ge y c with u|u
  · rw [P.before u cj];exact f j (by omega) (by omega)
  rw [P.across u b cj];have := f x b (Nat.lt_succ_self _);omega

theorem lowPay : 0 < A 0 c x := by
  have q := P.paid
  by_cases h : k = 0
  · rw [h] at q;omega
  rw [P.valid.lower (by omega : 0 < k) (Nat.lt_succ_of_le P.level) P.left (Nat.lt_succ_self _)
    (Nat.zero_lt_of_lt q)]
  exact P.D.diag (by have := P.left;omega)

theorem crossTop (l : a < c) (cy : c ≤ y) (yx : y ≤ x) (h : 0 < A 2 a y) :
    (∀ p, a < p → p < y+L → B 0 p (y+L) = 0) ∧ Roof B F (x+L+1) a (x+L) := by
  have cx := P.left
  obtain ⟨_,_,g,u,t,yt,tx,r⟩ := P.top (l.trans_le cy) (by omega) h
  have te : t = x := by
    by_contra z
    exact P.lowPay.ne' (r.closed l (by omega) (by omega) (Nat.lt_succ_self _))
  subst t
  refine ⟨?_,P.keepLarge r (by omega) (.inl l.ne)⟩
  intro p ap py
  rcases lt_or_ge p c with e|e
  · rw [P.before e cy,g p ap (by omega)]
  rcases lt_or_ge p x with m|m
  · rw [P.across e m cy]
    rcases cy.eq_or_lt with q|q
    · subst y
      have small := u x cx (Nat.lt_succ_self _)
      have pay := P.paid
      by_cases z : k = 0
      · rw [z] at pay;rw [Score.cap,z];simp;omega
      have a := P.large (by omega)
      have := P.valid.lower (by omega : 0 < k) (Nat.lt_succ_of_le P.level) cx (Nat.lt_succ_self _)
        (Nat.zero_lt_of_lt pay)
      omega
    rw [updated,g c l q]
    have z := P.D.diag (by omega : c < x+1)
    split
    · next s => have := s.2;omega
    omega
  obtain ⟨j,cj,rfl⟩ := P.split m
  have z := g j (by omega) (by omega)
  rw [P.liftD cj (by omega) (by omega),z]

theorem next : Guard B F (x+L+1) := by
  have cx := P.left
  refine ⟨P.validB,fun _ _ => P.floorB,?_⟩
  intro a y ay yn h
  rcases lt_or_ge y x with yx|yx
  · rw [P.fixed yx] at h
    obtain ⟨e,f,g,_⟩ := P.top ay (by omega) h
    rw [P.fixed yx,mark,if_pos (by omega : a < x)]
    exact ⟨e,f,fun p ap py => (P.fixed yx).trans (g p ap py),P.freezeTop ay yx h⟩
  obtain ⟨j,cj,rfl⟩ := P.split yx
  have z (v : ℕ) (l : j+L < v) (u : v < x+L+1)
      (q : ∀ w, j < w → w < x+1 → A 0 j w ≤ 1) : B 0 (j+L) v ≤ 1 := by
    obtain ⟨w,_,rfl⟩ := P.split (show x ≤ v by omega)
    exact P.tiny cj (by omega) (q w (by omega) (by omega))
  rcases lt_or_ge a x with ax|ax
  · rcases lt_or_ge a c with ac|ac
    · rw [P.before ac cj] at h ⊢
      obtain ⟨e,f,_,q,_⟩ := P.top (by omega : a < j) (by omega) h
      obtain ⟨m,r⟩ := P.crossTop ac cj (by omega) h
      rw [mark,if_pos ax]
      exact ⟨e,f,m,fun v l u => z v l u q,_,by omega,Nat.lt_succ_self _,r⟩
    rw [P.topAcross ac ax cj] at h;omega
  obtain ⟨p,cp,rfl⟩ := P.split ax
  rw [P.same cp (by omega),updated_above P.level] at h ⊢
  obtain ⟨e,f,g,q,t,jt,tx,r⟩ := P.top (by omega : p < j) (by omega) h
  rw [P.shifted cp]
  refine ⟨e,f,?_,fun v l u => z v l u q,t+L,by omega,by omega,P.liftRoof r cp (by omega) (by omega)⟩
  intro v pv vj
  obtain ⟨w,cw,rfl⟩ := P.split (show x ≤ v by omega)
  have e := g w (by omega) (by omega)
  rw [P.liftD cw (by omega) (by omega),e]
end Pay
end R5ZSelfPeak
