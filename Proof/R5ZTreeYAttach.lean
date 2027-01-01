import R5ZTreeYBoundary
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

def Floor (t : Expr) (j : ℕ) := ∀ x, 2 < x → x < j → 5 < num t.val x

theorem linked (b : Input t) (l : 2 < x) (v : x < len t) : (code t) G 2 x := by
  obtain ⟨_,q⟩ := under_digits (s:=t) l v (fun _ j r => b.four.trans_lt (b.body j (r.trans_lt v)))
  exact lower q (base_loc b.strong.toThin b.strong.wide) (minG q)

theorem small_at (b : Input t) (l : 2 < j) (v : j < len t) (a : num t.val j ≤ 6)
    (f : Floor t j) : Closed (code t) j ∧ ∀ ⦃g i⦄, 2 ≤ i → (code t) g i j → g = G := by
  have z : Closed (code t) j := by
    apply closed (code_order _)
    intro g i h w;have := f _ h (lt w);have := larger (touch w);omega
  refine ⟨z,?_⟩
  by_cases m : num t.val j = 5
  · intro g i _ w;exact ((b.five l v m).high w).1.antisymm (minG w)
  have p := plus_two b le_rfl l v (fun _ k w => b.four.trans_lt (b.body k (w.trans v))) (by
    intro i y u
    obtain rfl : i = 2 := (le_of_not_gt fun e => by obtain ⟨_,h⟩ := u;exact z e (lt h) le_rfl h).antisymm y
    exact (slot_four b.strong b.first).1) (by have := b.body l v;rw [b.four];omega)
  intro g i k u
  exact ((minG u).eq_or_lt.resolve_right fun h => (p.above u k).not_ge (above_min b.strong.toThin u h)).symm

theorem crossing (b : Input t) (l : 2 < j) (v : j < len t) (a : num t.val j ≤ 6)
    (f : Floor t j) (k : 2 ≤ r) (p : r < j) (h : j < x) (u : x < len t)
    (q : (code t).Return r x) : (code t).Return j x := by
  obtain ⟨z,m⟩ := small_at b l v a f
  have t₀ : ∀ ⦃g⦄, (code t) g 2 x → g = G := by
    intro g w
    by_contra n
    obtain ⟨_,_,i,s,u,_⟩ := code_order _ h l w (fun y => n (m le_rfl y))
    exact z i s le_rfl u
  have high : (code t) second 1 x := by
    apply (q (by omega : 1 < r)).mp
    rcases k.eq_or_lt with rfl|k
    · exact (slot_four b.strong b.first).1
    by_contra n
    have low : (code t).Peak r G 2 := by
      refine ⟨linked b k (p.trans v),?_⟩
      intro g i w
      rcases lt_trichotomy i 2 with e|rfl|e
      · rcases early b e w with rfl|rfl
        · exact ⟨le_rfl,fun _ => e.le⟩
        have : i = 1 := by
          by_contra h;exact gap.ne (b.strong.cross (by omega : i < 1) (by omega : 1 ≤ r) w).1.symm
        subst i;exact (n w).elim
      · exact ⟨(t₀ ((q k).mp w)).le,fun _ => le_rfl⟩
      exact (z e ((lt w).trans p) h.le ((q (lt w)).mp w)).elim
    let s := Dynamics.take t (r+1)
    have d : len s = r+1 := List.length_take.trans (min_eq_left (p.trans v))
    have y : Same (code s) (code t) (r+1) := by unfold s;rw [code_take];exact take_same _ _
    have r₀ := low_digit d (low.transport (y.symm (Nat.lt_succ_self _)))
    rw [same_num y d.ge (p.trans v) (Nat.lt_succ_self _),same_num y d.ge (p.trans v) (by omega : 2 < r+1),b.four] at r₀
    have := f _ k p;omega
  intro g i w
  constructor
  · intro y
    rcases lt_trichotomy i 2 with e|rfl|e
    · rcases lt_or_ge i 1 with u₀|u₀
      · exact (b.strong.attached (Nat.zero_le _) u₀ (by omega) (bound y)).mp y |>
          (b.strong.attached (Nat.zero_le _) u₀ (by omega) (bound high)).mpr
      obtain rfl : i = 1 := by omega
      exact lower high (loc y) (by rcases early b e y with rfl|rfl;exact gap.le;exact le_rfl)
    · obtain rfl := m le_rfl y;exact linked b (l.trans h) u
    exact (z e w le_rfl y).elim
  intro y
  by_contra n
  obtain ⟨a,g₀,e,w₀,d,o⟩ := code_order _ h w y n
  rcases lt_trichotomy a 2 with e|rfl|e
  · have : a = 1 := by omega
    subst a
    exact o (lower high (loc d) (by rcases early b e d with rfl|rfl;exact gap.le;exact le_rfl))
  · obtain rfl := m le_rfl d;exact o (linked b (l.trans h) u)
  exact z e w₀ le_rfl d

theorem attach (b : Input t) (l : 2 < j) (v : j < len t) (a : num t.val j ≤ 6)
    (f : Floor t j) (pre : Failure.Local ((code t).take j) 2) (post : Failure.Local (code t) j)
    (z : ∀ x, 2 < x → x < j → t.val.drop j ≤ t.val.drop x)
    (root : ∀ i, ¬(code t).Over 2 (j-2) i) : Failure.Local (code t) 2 := by
  obtain ⟨u,_⟩ := small_at b l v a f
  have safe : ∀ r d i, 2 ≤ r → r+d ≤ j → j ≤ i+d → ¬ (code t).Over r d i := by
    intro r d i k g e y
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    have n := y.width
    rcases k.eq_or_lt with rfl|k
    · rcases (show 2 ≤ x by omega).eq_or_lt with rfl|p
      · exact root _ (by rw [show 2+d-2=d by omega];exact y)
      obtain ⟨X,s,h,q⟩ := y.failed
      have c := s.carry (by omega : x < i+1) (linked b p (by omega))
      rw [push_at,push_right p.le] at c
      rcases (show x ≤ i by omega).eq_or_lt with rfl|r
      · obtain ⟨_,_,w,q,g,_⟩ := q.1 (lt c) c (u (by omega) (lt c) le_rfl)
        exact u (by omega) q le_rfl g
      exact u (by omega) (lt c) le_rfl ((h (by omega : x+d < i+d)).mp c)
    exact (z _ (by omega : 2 < x) (by omega)).not_gt (smaller k y (by omega) (by omega) v u)
  intro r d i k y
  have y₀ := y.start
  rcases lt_or_ge (i+d) j with h|h
  · exact pre k (y.change ((take_same _ _).restrict h))
  rcases lt_or_ge r j with p|p
  case inr => exact post p y
  rcases le_or_gt (r+d) j with e|e
  · exact safe _ _ _ k e h y
  have w := y.bound_end;rw [code_n] at w
  have g := crossing b l v a f k p e (by omega) (R5Z.Thin.over_return y)
  apply split_return (A:=code t) (r:=r) (d:=j-r) (L:=r+d-j) (j:=i) _ (by omega) (by omega)
  · intro i u;have := u.start;exact safe _ _ _ k (by omega) (by omega) u
  · rwa [Nat.add_sub_of_le p.le]
  · rw [Nat.add_sub_of_le p.le];apply Failure.start (code_order _);rwa [Nat.add_sub_of_le e.le]
  rwa [show j-r+(r+d-j)=d by omega]
end R5ZTreeY
