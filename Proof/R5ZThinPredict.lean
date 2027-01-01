import R5ZThinRank

/-! 沿一个真实返回把整词复制到落点。失败即预报词严格小于原词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {A B X Y : Table} {d e a b r j i L : ℕ} {s t : Expr}

structure Prediction (A X : Table) (r L : ℕ) : Prop where
  pos : 0 < L
  inside : r+L < A.n
  width : X.n = A.n+L
  pre : Same X A (r+L+1)
  slide : Slide A X r L A.n

theorem prediction (o : Ordered A) (u : 0 < L) (w : r+L < A.n) (v : A.Return r (r+L)) :
    ∃ x : Expr, Prediction A (code x) r L := by
  have p := Anchor.basic (a:=r) (d:=L) o (.refl _ _) v
  obtain ⟨C,g,c,m,y⟩ := p.extend (by omega : r ≤ A.n-1)
  obtain ⟨x,rfl⟩ := (y o o).represent
  rw [Nat.sub_add_cancel (by omega : 1 ≤ A.n)] at m
  exact ⟨x,u,w,by omega,c,m⟩

theorem Prediction.fails (p : Prediction (code s) (code t) r L) :
    (∃ j, (code s).Over r L j) ↔ t.val < s.val := by
  have w := p.width
  rw [code_n,code_n] at w
  constructor
  · rintro ⟨j,v⟩
    have y := v.start
    have k := v.bound_end
    obtain ⟨X,z,m,h⟩ := v.failed
    have f := slide_same (p.slide.restrict (by omega : j+1 ≤ (code s).n)) z y.le
      (p.pre.trans (m.symm.restrict (by omega)))
    rw [code_n] at k
    exact short_lex (by omega : j+L < len t) k ((f.restrict (Nat.le_succ _)).trans m) (f.symm.short h)
  intro l
  rcases Table.first_difference (code t) (code s) (len s) with v|⟨j,k,m,f⟩
  · have eq : Dynamics.take t (len s) = s := code_injective (by
      rw [code_take];exact Table.take_eq v (by rw [code_n];omega) (code_n s))
    exact (not_lt_of_path (eq ▸ path_take t (len s) : Dynamics.Path t s) l).elim
  rcases f with f|f
  · have a : r+L < j := by
      by_contra! h;exact f.2 (p.pre.match_col (by omega : j < r+L+1) _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : L ≤ j)
    exact ⟨i,p.pos,by omega,_,p.slide.restrict (by rw [code_n];omega),m,f⟩
  exact (lt_asymm l (show s.val < t.val from short_lex k (by omega : j < len t) m.symm f)).elim

theorem Prediction.foot (p : Prediction A X r L) (f : Footing A d b) (l : d ≤ r) :
    Footing X d b := by
  have z := p.inside
  have w := p.width
  refine ⟨f.first,by omega,?_⟩
  intro g i j k y t
  rcases lt_or_ge j (r+L) with m|m
  · exact (p.pre (by omega : j < r+L+1)).trans (f.fill k y (by omega))
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : L ≤ j)
  exact (p.slide.late (by omega : x < A.n) (by omega) (k.trans_le l)).trans
    (f.fill k (by omega) (by omega))

theorem Prediction.maps (p : Prediction A X r L) (q : Prediction B Y (mv d e r) L)
    (l : d ≤ r) (u : Footing A d b) (t : 0 < e) (w : A.n + e = B.n + d)
    (m : Maps d e A B A.n) : Maps d e X Y X.n := by
  have v := p.width
  have c : Cross A d e := fun ⦃_ _ _⦄ i j y => ⟨(u.cross i j y).1,t⟩
  have z : Cross X d e := fun ⦃_ _ _⦄ i j y => ⟨((p.foot u l).cross i j y).1,t⟩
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

theorem attached_foot (u : Attached A 0 1) (w : 1 ≤ A.n) : Footing A 1 0 := by
  refine ⟨Nat.one_pos,w,?_⟩
  intro g i j k t y;rw [u (Nat.zero_le _) k t y,Nat.le_zero]

theorem foot_attached (u : Footing A 1 0) : Attached A 0 1 := by
  intro g i j _ k t y;rw [u.fill k t y,Nat.le_zero]

theorem Slice.predict (f : Slice A B e b) (l : 1 ≤ r) (p : Prediction A X r L)
    (q : Prediction B Y (mv 1 e r) L) : Slice X Y e b := by
  have k := p.inside
  have u := attached_foot f.low (by omega)
  have v := mv_ge (e:=e) l
  have p' : Prediction A X (mv e 1 (mv 1 e r)) L := by rwa [mv_cancel l]
  exact ⟨q.foot f.toFooting v,by rw [p.width,q.width];have := f.length;omega,
    foot_attached (p.foot u l),p.maps q l u f.pos f.length f.fwd,
    q.maps p' v f.toFooting Nat.one_pos f.length.symm f.rev⟩

theorem transport_return (u : Footing A d a) (v : Footing B e b) (w : A.n+e = B.n+d)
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
end R5Z.Thin
