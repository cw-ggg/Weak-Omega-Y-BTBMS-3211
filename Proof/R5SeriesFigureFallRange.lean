import R5SeriesFigureFallVertical

/-! 同一个开区间内的全部加法主项在两种模式下都可且只可按同根幂式表示。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Fall
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Translator (EqualRank)
open R5Series.Figure.Gate.Zero (Clean)
open Ordinal
open scoped Ordinal
variable {K j r a m n : ℕ} {y v u w : GeneratedExpr} {x z t d : Cut} {p q s : Data}

def Image (K : ℕ) (s p : Data) := ∃ q, Index K q ∧ q.2 < (four s).2 ∧ p = whole s q

def Raised (K : ℕ) (s p : Data) := ∃ q, Index K q ∧ q.2 < (four s).2 ∧ p = raise s q

noncomputable section

theorem whole_iff (f : Floor K s) (l : (four s).2 < (Ord.V (K+1) 2).val.val)
    (g : s.2 < p.2) (h : p.2 < (four s).2) (e : EqualRank p.1 p.2) :
    Image K s p ↔ R5Global.Atom p.1 := by
  constructor
  · rintro ⟨q,b,c,rfl⟩;exact (point f l b c).2.1
  intro b
  obtain ⟨v,z,y,x,rfl,r,k⟩ := f.step
  obtain ⟨u,t,m,n,o⟩ := e
  rw [← n] at g;rw [r,← n] at h;rw [r] at l
  rw [← m,R5Global.atom_iff,o] at b
  obtain ⟨a,d,c,t0⟩ := Zero.exponent k.base.fixed.fixed ((Nest.rank_lt t z).mpr g) b.2
  have u0 := c.trans_lt ((Nest.rank_lt x _).mpr h)
  obtain ⟨v',t',i,b0⟩ := Short.exists K d (u0.trans ((Nest.rank_lt _ _).mpr l))
  have q := i.trans_lt u0
  obtain ⟨w',z',p0,n0,y',_⟩ := k.whole l b0.1 q
  rw [i,← t0] at y'
  obtain rfl := Anchor.eq_rank y'
  have t' : u = w' := (typein_inj OmegaY.PTO.Before).mp (o.trans n0.symm)
  exact ⟨_,b0.1,by rw [r];exact (Nest.rank_lt _ _).mp q,p0.trans (Prod.ext (t' ▸ m) n) |>.symm⟩

theorem raise_clean (f : Floor K s) (l : (four s).2 < (Ord.V (K+1) 2).val.val)
    (b : Index K q) (c : q.2 < (four s).2) : Clean (raise s q).1 := by
  have e := raised f b c
  have w : Short K (raise s q) := ⟨e.1,e.2.2.trans l⟩
  obtain ⟨v,z,y,x,rfl,r,k⟩ := f.step
  obtain ⟨u,t,rfl,a⟩ := b
  rw [r] at c
  obtain ⟨u',t',g,_,m,_⟩ := k.local_rank (u:=u) (t:=t) ⟨_,_,rfl,a⟩ ((Nest.rank_lt _ _).mpr c)
  rw [g] at w ⊢
  apply (Zero.principal_iff w).mpr
  rw [m,R5Global.Power.power_eq k.base.fixed.fixed];exact isPrincipal_add_omega0_opow _

theorem raised_iff (f : Floor K s) (l : (four s).2 < (Ord.V (K+1) 2).val.val)
    (g : s.2 < p.2) (h : p.2 < (four s).2) (e : Index K p) :
    Raised K s p ↔ Clean p.1 := by
  constructor
  · rintro ⟨_,b,c,rfl⟩;exact raise_clean f l b c
  intro b
  have w : Short K p := ⟨e,h.trans l⟩
  obtain ⟨v,z,y,x,rfl,r,k⟩ := f.step
  obtain ⟨u,t,rfl,a⟩ := e
  rw [r] at h l
  obtain ⟨o,d,c,t0⟩ := Zero.exponent k.base.fixed.fixed ((Nest.rank_lt t z).mpr g)
    ((Zero.principal_iff w).mp b)
  have u0 := c.trans_lt ((Nest.rank_lt x _).mpr h)
  obtain ⟨v',t',i,b0⟩ := Short.exists K d (u0.trans ((Nest.rank_lt _ _).mpr l))
  have q := i.trans_lt u0
  obtain ⟨w',z',p0,n0,y',_⟩ := k.local_rank b0.1 q
  rw [i,← t0] at y'
  obtain rfl := Anchor.eq_rank y'
  refine ⟨_,b0.1,by rw [r];exact (Nest.rank_lt _ _).mp q,?_⟩
  rw [p0];exact Prod.ext ((w.1.equal n0).mpr rfl) rfl

theorem inside (a : Roof K j r p) (h : 0 < r) (b : Occupied K j r p s) (e : EqualRank q.1 q.2)
    (l : s.2 < q.2) (u : q.2 < (four s).2) : Image K s q ↔ R5Global.Atom q.1 :=
  whole_iff (floor a h b) (short a h b).2.2 l u e

theorem local_inside (a : Roof K j r p) (h : 0 < r) (b : Occupied K j r p s) (e : Index K q)
    (l : s.2 < q.2) (u : q.2 < (four s).2) : Raised K s q ↔ Clean q.1 :=
  raised_iff (floor a h b) (short a h b).2.2 l u e

end
end R5Series.Figure.Gate.Fall
