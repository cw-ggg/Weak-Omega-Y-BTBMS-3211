import R5ZTreeYCore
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

/-- 4 以前的两行在整枚块内的上界。 -/
def Early (A : Table) := ∀ ⦃g i j⦄, i < 2 → A g i j → g = G ∨ g = second

def Middle (B : Table) (L : ℕ) := ∀ ⦃g i⦄, 2 ≤ i → B g i (2+L) → g = G

theorem early (b : Input s) : Early (code s) := by
  intro g i j y u
  rcases lt_or_ge i 1 with l|l
  · exact .inl (b.strong.cross l (by have := lt u;omega) u).1
  obtain rfl : i = 1 := by omega
  have f := slot_four b.strong b.first
  have z : g ≤ second := by
    rcases (show 2 ≤ j from lt u).eq_or_lt with e|e
    · exact f.2 _ (by rwa [e])
    by_contra! a
    obtain ⟨_,_,r,t,_⟩ := code_order s e Nat.one_lt_two u (fun d => a.not_ge (f.2 _ d))
    omega
  exact only_B b.strong.toThin f u (z.trans_lt next_gap)

theorem below (k : A.Slide B 2 L (x+1)) (c : Early A) (f : Middle B L)
    (w : i < x+1) (z : 2 ≤ i) (e : Loc B (push 2 L i) g) :
    g = G ∨ g = second ∨ bare (2+L) 0 ≤ g := by
  induction g generalizing i with
  | sky => exact False.elim (by rcases e.atCol with y|⟨_,_,y,_⟩;exact Table.pos y rfl;cases y)
  | tip P j d ih =>
    have small (b : j < 2+L) : P.tip j d = G ∨ P.tip j d = second := by
      have a : B (P.tip j d) j (push 2 L i) := by
        rcases e.atCol with a|⟨_,_,eq,_⟩
        · exact a
        cases eq;rw [push_right z] at b;omega
      rcases lt_or_ge j 2 with t|t
      · exact c t ((k.early w t).mp a)
      rcases z.eq_or_lt with rfl|r
      · rw [push_at] at a;exact .inl (f t a)
      exact .inl (f t (k.middle w r t b a))
    rcases lt_or_ge j (2+L) with b|b
    · exact (small b).imp_right Or.inl
    right;right
    rcases e.prefix with rfl|y
    · rcases b.eq_or_lt with rfl|t
      · exact (bare_mono _).monotone (Nat.zero_le _)
      exact (Addr.tip_left _ t _ _).le
    have hd := (Addr.permits_iff (Table.pos y)).mp e.valid.2.2
    have j' : j ≤ push 2 L i := by
      rcases e.atCol with a|⟨_,_,eq,_⟩
      · exact (lt a).le
      cases eq;exact le_rfl
    rw [push_right z] at j'
    have v := ih (i:=j-L) (by omega) (by omega)
      (by rw [push_right (by omega : 2 ≤ j-L),Nat.sub_add_cancel (by omega : L ≤ j)];exact dest y)
    rcases v with rfl|rfl|v
    · exact (Nat.not_lt_zero _ hd).elim
    · exact (Nat.not_lt_zero _ hd).elim
    have m : bare (2+L) 0 < P := v.lt_of_ne (by rintro rfl;exact Nat.not_lt_zero _ hd)
    have l : 2+L < j := by
      rcases b.eq_or_lt with rfl|l
      · rcases lt_or_ge P.q 2 with r|r
        · have a := c r ((k.late (by omega : 2 < x+1) le_rfl r).mp y)
          rcases a with rfl|rfl <;> exact (Nat.not_lt_zero _ hd).elim
        rw [f r y] at hd;exact (Nat.not_lt_zero _ hd).elim
      exact l
    exact (Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩) l m d).le

theorem open_gap (k : A.Slide B 2 L (x+1)) (c : Early A) (f : Middle B L)
    (r : A h a x) : OpenBelow A B (push 2 L) a h := by
  intro g v w
  obtain ⟨u,t,q,z⟩ := (k.round (Nat.lt_succ_of_lt (lt r))).iff_le k.strict v (valid r) w.le
  refine ⟨_,t,z.lt_of_ne ?_,q.cap⟩
  rintro rfl
  have eq := (q.at_cut v.valid w.ne).1
  have d := (q.new w.ne).2
  have a₀ : 2 ≤ a := by
    rcases (loc r).atCol with b|⟨_,_,e,_⟩
    · exact eq ▸ (lt b).le
    cases e;exact eq.ge
  have en : u = third := by
    cases u with
    | sky => contradiction
    | tip P i n =>
      change i = 2 at eq;change n = 0 at d;subst i n
      rcases (loc r).prefix with rfl|y
      · rfl
      have z := (Addr.permits_iff (Table.pos y)).mp (valid r).2.2
      rcases c (lt y) y with rfl|rfl <;> exact (Nat.not_lt_zero _ z).elim
  subst u
  rcases below k c f (Nat.lt_succ_of_lt (lt r)) a₀ v with rfl|rfl|l
  · exact (gap.trans next_gap).ne (q.unique (Round.same k.strict (h:=G) (by exact ⟨trivial,Nat.zero_le _,trivial⟩))).symm
  · exact next_gap.ne (q.unique (Round.same k.strict (h:=second) (by exact ⟨trivial,Nat.zero_le _,trivial⟩))).symm
  exact w.not_ge l
end R5ZTreeY
