import R5ZSelfPeakGuard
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
theorem split (h : x ≤ y) : ∃ v, c ≤ v ∧ y = v + L := by
  have := P.left;exact ⟨y-L,by omega,by omega⟩

theorem liftRoof (r : Roof A H (x+1) a t) (ca : c ≤ a) (at' : a ≤ t) (tx : t ≤ x) :
    Roof B F (x+L+1) (a+L) (t+L) := by
  have cx := P.left
  constructor
  · intro q v aq qt tv vn
    obtain ⟨p,cp,rfl⟩ := P.split (show x ≤ q by omega)
    obtain ⟨j,_,rfl⟩ := P.split (show x ≤ v by omega)
    have u := r.closed (show a < p by omega) (by omega) (show t < j by omega) (by omega)
    rw [P.liftD cp (by omega) (by omega),u]
  intro v av vt h
  obtain ⟨j,cj,rfl⟩ := P.split (show x ≤ v by omega)
  rw [P.diag ca,P.same ca (by omega)] at h
  have l : A 1 a a ≤ A 1 a j := by
    unfold updated at h;split at h <;> split at h <;> simp only [branch] at * <;> omega
  obtain ⟨g,f⟩ := r.active (by omega : a < j) (by omega) l
  rw [P.diag cj,P.diag ca,P.shifted cj]
  refine ⟨?_,f⟩
  have z := (P.M.branch_iff (k:=k) (i:=1) (c:=c) (show a ≤ j by omega) (by omega))
  unfold updated
  split
  · next w =>
    have h' : A 1 c c ≤ A 1 a a := by
      rcases ca.eq_or_lt with e|e
      · rw [e]
      have q := P.M.same e (show a < j by omega) (by omega)
      have u := P.M.strict e (by omega)
      have m := w.1.2.2
      omega
    rw [if_pos ⟨(z (by omega)).mpr w.1,h'⟩];omega
  next w =>
    split
    · next b => exact (w ⟨(z (b.2.trans l)).mp b.1,by omega⟩).elim
    omega

theorem closeEarly (r : Roof A H (x+1) a t) (tx : t < x)
    (jump : c ≤ a ∨ t < c) : Roof B F (x+L+1) a t := by
  constructor
  · intro p v ap pt tv vn
    rcases lt_or_ge v x with l|l
    · rw [P.fixed l,r.closed ap pt tv (by omega)]
    obtain ⟨j,cj,rfl⟩ := P.split l
    rcases jump with h|h
    · rw [P.across (by omega) (by omega) cj,r.closed ap pt tx (Nat.lt_succ_self _)]
      omega
    rw [P.before (by omega) cj,r.closed ap pt (by omega) (by omega)]
  intro v av vt h
  rw [P.fixed (by omega),P.fixed (by omega)] at h
  rw [P.fixed (by omega),P.fixed (by omega),mark,if_pos (by omega : v < x)]
  exact r.active av vt h

theorem off (p : a < x) (u : c ≤ a) (l : c ≤ v) (j : c < a ∨ k < 2) :
    B 1 a (v+L) < A 1 a a := by
  have pos := P.M.diag (show a < x+1 by omega)
  have h := P.paid
  have := P.level
  rw [P.across u p l,Score.cap]
  by_cases b : k = 2
  · rw [b] at h
    have z := (P.top P.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt h)).2.2.1 a (by omega) p
    by_contra! q
    have f := P.valid.lower (by decide : 0 < 1) (by decide) p (Nat.lt_succ_self _)
      (show 0 < A 1 a x by omega)
    have := P.D.diag (by omega : a < x+1);omega
  rw [if_neg (by omega : ¬1<k)]
  split
  · next e =>
    rw [←e] at h
    rcases u.eq_or_lt with e|f
    · subst a;have := P.M.bound p (Nat.lt_succ_self _);omega
    have := P.M.same f p (Nat.lt_succ_self _)
    have := P.M.strict f (by omega)
    omega
  omega

theorem keepLarge (r : Roof A H (x+1) a x) (ax : a < x) (j : a ≠ c ∨ k < 2) :
    Roof B F (x+L+1) a (x+L) := by
  constructor
  · intro p v _ _ _ _;omega
  intro v av vt h
  rw [P.fixed ax] at h
  rw [P.fixed ax]
  rcases lt_or_ge v x with l|l
  · rw [P.fixed l] at h
    rw [P.fixed l,mark,if_pos l];exact r.active av l.le h
  obtain ⟨u,cu,rfl⟩ := P.split l
  rcases le_or_gt c a with ca|ca
  · exact ((P.off ax ca cu (by omega)).not_ge h).elim
  rw [P.before ca cu] at h
  obtain ⟨e,b⟩ := r.active (by omega : a < u) (by omega) h
  rw [P.diag cu,P.shifted cu,updated]
  refine ⟨?_,b⟩
  split
  · next q =>
    have ht := P.level
    have g := P.paid;rw [show k=2 by have := q.1.1;omega] at g
    have f := (P.roof P.left (Nat.zero_lt_of_lt g) (v:=x) P.left le_rfl
      (P.base P.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt g)).ge).1
    have ap : A 1 a a ≤ A 1 a c := by
      have y := P.M.same_le ca.le cu (by omega)
      have z := P.M.strict ca (by omega)
      have := q.1.2.2
      omega
    have am := P.M.strict ca (by omega)
    have hcx := P.base P.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt g)
    have hax := P.M.same ca P.left (Nat.lt_succ_self _)
    have := (r.active ax le_rfl (by omega)).1;omega
  exact e

theorem extend (r : Roof A H (x+1) a t) (tx : t ≤ x) (ax : a < x)
    (new : a = c → k = 2 → y < x) (yt : y ≤ t) :
    ∃ z, y ≤ z ∧ z < x+L+1 ∧ Roof B F (x+L+1) a z := by
  rcases tx.eq_or_lt with e|l
  · subst t
    by_cases h : a = c ∧ k = 2
    · obtain ⟨rfl,rfl⟩ := h
      have := new rfl rfl
      refine ⟨x-1,by omega,by omega,?_,?_⟩
      · intro p v ap pt tv vn
        obtain ⟨u,cu,rfl⟩ := P.split (show x ≤ v by omega)
        have b := (P.top P.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt P.paid)).2.2.1 p ap (by omega)
        rw [P.across ap.le (by omega) cu,b];omega
      intro v av vt b
      rw [P.fixed ax,P.fixed (by omega)] at b
      rw [P.fixed ax,P.fixed (by omega),mark,if_pos (by omega : v < x)]
      exact r.active av (by omega) b
    exact ⟨_,by omega,lt_add_one _,P.keepLarge r ax (by have := P.level;omega)⟩
  have j : c ≤ a ∨ t < c := by
    by_contra! q
    have h := r.closed q.1 q.2 l (Nat.lt_succ_self _)
    have z := P.paid
    by_cases b : k = 0
    · rw [b] at z;omega
    have e := P.valid.lower (by omega : 0 < k) (Nat.lt_succ_of_le P.level) P.left (Nat.lt_succ_self _)
      (Nat.zero_lt_of_lt z)
    have := P.D.diag (by omega : c < x+1);omega
  exact ⟨t,yt,by omega,P.closeEarly r l j⟩
end Pay
end R5ZSelfPeak
