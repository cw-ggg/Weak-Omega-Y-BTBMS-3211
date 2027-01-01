import R5ZSelfPeakStep
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfPeak
open OneY.PairPTO Score
variable {A : Scores} {H : ℕ → Prop} {x c k d a t i p y v n : ℕ}
def Cold (A : Scores) (H : ℕ → Prop) (n : ℕ) := ∀ ⦃p v⦄, p < v → v < n → H p → A 1 p v < A 1 p p
namespace Pay
variable (P : Pay A H x c k d)
local notation "B" => (Scores.copy A c x k d)
local notation "F" => (mark H c x)
local notation "L" => (x-c)
include P
theorem stay (q : Cold A H (x+1)) : Cold B F (x+L+1) := by
  intro p v pv b h
  have := P.left
  rcases lt_or_ge v x with l|l
  · rw [P.fixed l,P.fixed (by omega)]
    apply q pv (by omega);rwa [mark,if_pos (by omega : p < x)] at h
  obtain ⟨j,cj,rfl⟩ := P.split l
  rcases lt_or_ge p x with u|u
  · rw [P.fixed u];rw [mark,if_pos u] at h
    rcases lt_or_ge p c with e|e
    · rw [P.before e cj];exact q (by omega) (by omega) h
    rw [P.across e u cj];have := q u (Nat.lt_succ_self _) h;omega
  obtain ⟨r,cr,rfl⟩ := P.split u
  rw [P.shifted cr] at h
  have l := q (by omega : r < j) (by omega) h
  rw [P.same cr (by omega),P.diag cr,updated,updated]
  split
  · next w => rw [if_pos ⟨w.1,w.2.trans l.le⟩];omega
  split <;> omega
end Pay

open OneY OneY.Numeric OneY.Normalization Native Native.Blocks R5ZHZYMountain
variable {s : ZeroY.Expr} {z : RootAddress}

theorem dim (h : Bad s z) : length s = last s + 1 := by
  unfold last;have := h.nonempty;omega

theorem prepare (h : Bad s z) (l : z.layer ≤ 2) (g : Guard (T s) H (length s))
    (q : Cold (T s) H (length s)) (n : ℕ) :
    ∃ E W, Window (Bad.edge h) 3 n E ∧
    Guard E W (last s + offset z.column (last s) n+1) ∧
    Cold E W (last s + offset z.column (last s) n+1) ∧
    ∀ b ≤ n, ∀ v < last s, W (shifted s z b v) ↔ H v := by
  have left := h.left
  change z.column < last s at left
  induction n with
  | zero =>
    rw [dim h] at g q
    simp only [offset,Nat.zero_mul,Nat.add_zero]
    refine ⟨T s,H,⟨?_,?_⟩,g,q,?_⟩
    · intro i p y _ py yx;simp only [offset,Nat.zero_mul,Nat.add_zero] at yx;exact (first (Bad.edge h) i py yx).symm
    · intro i p y _ _ _ _;simp only [offset,Nat.zero_mul,Nat.add_zero,raised_zero];rfl
    intro b hb v _;rw [Nat.eq_zero_of_le_zero hb,shifted,move_zero]
  | succ n ih =>
    obtain ⟨E,W,w,u,f,m⟩ := ih
    let a := offset z.column (last s) n
    have r : Pay E W (last s+a) (z.column+a) z.layer z.row :=
      ⟨u,by omega,l,w.pay (Nat.lt_succ_of_le l)⟩
    have e : last s + offset z.column (last s) (n+1) = last s+a+(last s+a-(z.column+a)) := by
      unfold a offset;rw [Nat.succ_mul];omega
    refine ⟨_,_,w.next,e.symm ▸ r.next,e.symm ▸ r.stay f,?_⟩
    intro b hb v vx
    change mark W (z.column+a) (last s+a) (R5ZHZYMountain.move z.column (last s) b v) ↔ H v
    rcases (Nat.le_of_lt_succ (Nat.lt_succ_of_le hb)).eq_or_lt with h'|h'
    · subst b
      by_cases cv : v < z.column
      · have t := m 0 (Nat.zero_le _) v vx
        rw [shifted,move_zero] at t
        rwa [R5ZHZYMountain.move,if_pos cv,mark,if_pos (by omega : v < last s+a)]
      have l : z.column+a ≤ shifted s z n v := by
        rw [shifted,R5ZHZYMountain.move,if_neg cv];unfold a offset;omega
      rw [show R5ZHZYMountain.move z.column (last s) (n+1) v = shifted s z n v + (last s+a-(z.column+a)) by
        simp only [shifted,R5ZHZYMountain.move,if_neg cv,Nat.succ_mul];omega,r.shifted l,m _ le_rfl _ vx]
    have b' : b ≤ n := by omega
    have t := Nat.mul_le_mul_right (last s-z.column) b'
    have y : R5ZHZYMountain.move z.column (last s) b v < last s+a := by unfold R5ZHZYMountain.move a offset;split <;> omega
    rw [mark,if_pos y];exact m _ b' _ vx

theorem restrict {E : Scores} (g : Guard A H n) (q : Cold A H n) (l : v ≤ n)
    (u : Scores.Valid E 3 v) (h : ∀ ⦃i p j⦄, i < 3 → p ≤ j → j < v → E i p j = A i p j) :
    Guard E H v ∧ Cold E H v := by
  refine ⟨⟨u,?_,?_⟩,?_⟩
  · intro p j a b e;rw [h (by decide) a.le b] at e;rw [h (by decide) le_rfl (a.trans b)]
    exact g.floor a (by omega) e
  · intro a y ay yv e
    rw [h (by decide) ay.le yv] at e ⊢
    obtain ⟨d,f,m,b,t,yt,tn,r⟩ := g.top ay (by omega) e
    refine ⟨d,f,fun p ap py => (h (by decide) py.le yv).trans (m _ ap py),?_,min t (v-1),by omega,by omega,?_,?_⟩
    · intro w yw wv;rw [h (by decide) yw.le wv];exact b _ yw (by omega)
    · intro p j ap pt tj jv;rw [h (by decide) (by omega) jv];exact r.closed ap (by omega) (by omega) (by omega)
    intro j aj jt q
    rw [h (by decide) le_rfl (by omega),h (by decide) aj.le (by omega)] at q
    rw [h (by decide) le_rfl (by omega),h (by decide) le_rfl (by omega)]
    exact r.active aj (by omega) q
  intro p j a b e;rw [h (by decide) a.le b,h (by decide) le_rfl (a.trans b)]
  exact q a (by omega) e

theorem transfer (h : Bad s z) (l : z.layer ≤ 2) (g : Guard (T s) H (length s))
    (q : Cold (T s) H (length s)) (n : ℕ) :
    ∃ W, Guard (T (expand s n)) W (length (expand s n)) ∧ Cold (T (expand s n)) W (length (expand s n)) ∧
    ∀ b ≤ n, ∀ v < last s, W (shifted s z b v) ↔ H v := by
  obtain ⟨E,W,w,r,f,m⟩ := prepare h l g q n
  have u : length (expand s n) = last s + offset z.column (last s) n := h.width n
  have ⟨a,b⟩ := restrict r f (by omega : length (expand s n) ≤ _) (scores_valid (word (expand s n)) _ _)
    (fun i p j hi pj jv => (actual h jv).trans (w.visible hi pj (jv.trans_eq u)).symm)
  exact ⟨_,a,b,m⟩
end R5ZSelfPeak
