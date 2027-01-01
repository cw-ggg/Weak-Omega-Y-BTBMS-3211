import R5ZYZoneDigits
/-! 依 R5ZThinPredict，固定片外支付在整段预测中不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
theorem foot (p : Prediction A X r L) (f : Footing A d P) (l : d ≤ r) :
    Footing X d P := by
  have z := p.inside
  have w := p.width
  refine ⟨f.pos,f.zero,by omega,?_⟩
  intro g i j k y t
  rcases lt_or_ge j (r+L) with m|m
  · exact (p.pre (by omega : j < r+L+1)).trans (f.fill k y (by omega))
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : L ≤ j)
  exact (p.slide.late (by omega : x < A.n) (by omega) (k.trans_le l)).trans
    (f.fill k (by omega) (by omega))

theorem maps (p : Prediction A X r L) (q : Prediction B Y (mv d e r) L)
    (l : d ≤ r) (u : Footing A d P) (t : 0 < e) (w : A.n + e = B.n + d)
    (m : Maps d e A B A.n) : Maps d e X Y X.n := by
  have v := p.width
  have c : Cross A d e := fun ⦃_ _ _⦄ i j y => ⟨(u.cross i j y).1,t⟩
  have z : Cross X d e := fun ⦃_ _ _⦄ i j y => ⟨((foot p u l).cross i j y).1,t⟩
  intro h i j s y o
  induction j using Nat.strongRecOn generalizing i h with
  | ind j ih =>
    have dj := s.trans (lt o).le
    rcases le_or_gt j (r+L) with k|k
    · have b : mv d e j < mv d e r+L+1 := by unfold mv;split_ifs <;> omega
      have a := (p.pre (Nat.lt_succ_of_le k)).mp o
      exact (q.pre b).mpr (m s (bound a) a)
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : L ≤ j)
    have b : x < A.n := by omega
    have a : r < x := by omega
    have prior : Maps d e X Y (x+L) := fun ⦃_ _ _⦄ t u h => ih _ u t (u.trans y) h
    rw [← push_right a.le] at o prior ⊢
    exact Maps.slide l s a b p.slide q.slide (by unfold mv;split <;> omega) c z m prior o

theorem attached_foot (u : Attached A 0 1) (w : 1 ≤ A.n) : Footing A 1 (· = 0) := by
  refine ⟨Nat.one_pos,rfl,w,?_⟩
  intro g i j k t y;rw [u (Nat.zero_le _) k t y]

theorem foot_attached (u : Footing A 1 (· = 0)) : Attached A 0 1 := by
  intro g i j _ k t y;rw [u.fill k t y]

theorem Slice.predict (f : Slice A B e P) (l : 1 ≤ r) (p : Prediction A X r L)
    (q : Prediction B Y (mv 1 e r) L) : Slice X Y e P := by
  have k := p.inside
  have u := attached_foot f.low (by omega)
  have v := mv_ge (e:=e) l
  have p' : Prediction A X (mv e 1 (mv 1 e r)) L := by rwa [mv_cancel l]
  exact ⟨foot q f.toFooting v,by rw [p.width,q.width];have := f.length;omega,
    foot_attached (foot p u l),maps p q l u f.pos f.length f.fwd,
    maps q p' v f.toFooting Nat.one_pos f.length.symm f.rev⟩

theorem transport_return (u : Footing A d Q) (v : Footing B e P) (w : A.n+e = B.n+d)
    (m : Maps d e A B A.n) (n : Maps e d B A B.n) (l : d ≤ r) (y : r+L < A.n)
    (k : A.Return r (r+L)) : B.Return (mv d e r) (mv d e r+L) := by
  intro g i t
  have x := mv_ge (e:=e) l
  have z : mv d e r+L < B.n := by unfold mv;split <;> omega
  rcases lt_or_ge i e with p|p
  · exact (v.fill p x (by omega)).trans (v.fill p (by omega) z).symm
  have c : Cross B e d := fun ⦃_ _ _⦄ i j h => ⟨(v.cross i j h).1,u.pos⟩
  have h : mv e d i < r := by unfold mv at *;split_ifs at * <;> omega
  constructor <;> intro f
  · have u' := n p (bound f) f
    rw [mv_cancel l] at u'
    have q := m (mv_ge p) y ((k h).mp u')
    rw [back_addr c p f,mv_cancel p,mv_add l] at q;exact q
  have u' := n p (bound f) f
  rw [mv_add x,mv_cancel l] at u'
  have q := m (mv_ge p) (by omega : r < A.n) ((k h).mpr u')
  rw [back_addr c p f,mv_cancel p] at q;exact q

end R5ZYZone
