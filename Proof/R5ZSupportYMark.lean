import R5ZSupportYWindow
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {g h : Addr} {q : ℕ}

abbrev third := bare 2 0

theorem next_gap : second < third := Addr.tip_left _ (by decide : 1 < 2) _ _

def Mark (t : Expr) (j i : ℕ) := (2 ≤ i ∧ i < j ∧ Slot (code t) i j (some second)) ∨
  (i = 2 ∧ Slot (code t) 1 j (some second) ∧ Slot (code t) 2 j (some G))

def Bad (t : Expr) (j i : ℕ) := Mark t j i ∧ ∀ k, Mark t j k → k ≤ i

theorem Bad.unique (u : Bad t j a) (v : Bad t j i) : a = i := (v.2 _ u.1).antisymm (u.2 _ v.1)

theorem unique_child (h : A.Child p x) (g : A.Child i x) : p = i :=
  le_antisymm (le_of_not_gt (fun y => g.last y h.path)) (le_of_not_gt (fun y => h.last y g.path))

theorem changed_slot {r : Option Addr} (e : Same A B (x+1)) (k : Slot A i x r) : Slot B i x r := by
  cases r with
  | none => exact fun _ t => k _ ((e (Nat.lt_succ_self _)).mpr t)
  | some h => exact ⟨(e (Nat.lt_succ_self _)).mp k.1,fun _ t => k.2 _ ((e (Nat.lt_succ_self _)).mpr t)⟩

theorem no_marked (u : Thin s) (k : (code s).Slide B 1 1 (x+1)) (l : 1 ≤ i) (b : i < x) :
    ¬Slot B (i+1) (x+1) (some second) := by
  intro f
  obtain ⟨_|h,y⟩ := slot_exists (code s) i x
  · exact (slot_map k (Nat.lt_succ_self _) l b y) _ f.1
  have e : h.map (push 1 1) = second := Option.some.inj (slot_unique (slot_map k (Nat.lt_succ_self _) l b y) f)
  rcases (minG y.1).eq_or_lt with rfl|d
  · contradiction
  have v : third ≤ second := e ▸ ((Addr.strict k.strict).monotone (above_min u y.1 d))
  exact next_gap.not_ge v

theorem clean (u : Strong s) (k : (code s).Slide (code t) 1 1 (x+1))
    (a : Slot (code t) 1 2 (some second)) (y : (code t) G 0 1) (l : 1 < x) : ∀ i, ¬ Mark t (x+1) i := by
  rintro i (⟨b,j,m⟩|⟨rfl,m,v⟩)
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact no_marked u.toThin k (by omega) (by omega) m
  have z := one_link u.upper ((u.pre (by decide : 1 < 2)).mpr (base_peak 0).bit)
  have w : x < (code s).n := by
    obtain ⟨_,h,_⟩ := (k.back (Nat.lt_succ_self _) l (Scale.Group.last k.strict 1) (g:=G) (by rw [push_right l.le];exact v.1)).2
    exact bound h
  have c := cap_cells k a y u.cross (fun _ b j => z b (j.trans_lt w))
  obtain ⟨h,r⟩ := slot_max (touch (z l w))
  have d := slot_unique (c.middle l le_rfl (r:=some h) r) m
  rw [inserted,if_neg (by decide : ¬1=0)] at d
  split at d
  · next b =>
      obtain ⟨_,e,p⟩ := b;cases e
      exact gap.not_ge (p.trans ((Failure.raised h 1 1).trans (v.2 _ (by have z := k.carry (Nat.lt_succ_self _) r.1;rw [push_right l.le] at z;exact z))))
  contradiction

theorem slide_child (k : A.Slide B 1 1 (x+1)) (b : A.Child p x) (l : 1 ≤ p) : B.Child (p+1) (x+1) := by
  obtain ⟨⟨_,e⟩,z⟩ := b
  have m := k.carry (Nat.lt_succ_self _) e
  rw [push_right l,push_right (l.trans (lt e).le)] at m
  refine ⟨touch m,?_⟩
  rintro j y ⟨h,f⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨_,w,_⟩ := (k.back (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ (lt f)) (Scale.Group.last k.strict i)
    (by rw [push_right (by omega : 1 ≤ i),push_right (by have := lt e;omega : 1 ≤ x)];exact f) (g:=h)).2
  exact z (by omega) (touch w)

theorem only_B (u : Thin t) (f : Slot (code t) 1 2 (some second))
    (b : (code t) g i j) (y : g < third) : g = G ∨ g = second := by
  induction g generalizing i j with
  | sky => exact (Table.pos b rfl).elim
  | tip P q n ih =>
    rcases (loc b).prefix with rfl|v
    · rcases Nat.eq_zero_or_pos q with rfl|m
      · exact .inl (u.cross Nat.one_pos (lt (root b)) (root b)).1
      rcases (show 1 ≤ q from m).eq_or_lt with rfl|l
      · have r := root b
        have h : bare 1 n ≤ second := by
          rcases (show 2 ≤ j from lt r).eq_or_lt with rfl|l
          · exact f.2 _ r
          by_contra! w
          obtain ⟨_,_,a,b,_⟩ := code_order t l Nat.one_lt_two r (fun z => w.not_ge (f.2 _ z))
          omega
        exact .inr (h.antisymm ((bare_mono _).monotone (Nat.zero_le _)))
      rcases (show 2 ≤ q from l).eq_or_lt with rfl|l
      · exact (y.not_ge ((bare_mono _).monotone (Nat.zero_le _))).elim
      exact (y.not_ge (Addr.tip_left _ l _ _).le).elim
    have d := (Addr.permits_iff (Table.pos v)).mp (valid b).2.2
    have a : 2 < q := by
      by_contra! l
      have h := lt v
      rcases lt_or_ge P.q 1 with z|z
      · rw [(u.cross z (by omega) v).1] at d;exact Nat.not_lt_zero _ d
      obtain rfl : q = 2 := by omega
      have eq := f.2 _ (by rwa [show 1 = P.q by omega] : (code t) P 1 2)
      rcases (minG v).eq_or_lt with rfl|a
      · exact Nat.not_lt_zero _ d
      rw [eq.antisymm (above_min u v a)] at d;exact Nat.not_lt_zero _ d
    have h : P < third := by
      by_contra! w
      have b : third < P := w.lt_of_ne (by rintro rfl;exact Nat.not_lt_zero _ d)
      exact y.not_ge (Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩) a b n).le
    rcases ih v h with rfl|rfl <;> exact (Nat.not_lt_zero _ d).elim
end R5Z.Letter.SupportY
