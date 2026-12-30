import R5SeriesFigureZeroWhole

/-! 在每个零父号窗口内，整秩幂式的像恰为加法主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Translator (EqualRank)
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {K i j : ℕ} {u v w y : GeneratedExpr} {z t x : Cut} {p q f s : Data}

def Image (K j : ℕ) (p s : Data) := ∃ q, Index K q ∧ q.2 < p.2 ∧ s = whole j p q

noncomputable section

theorem Image.spec (a : Roof K j 0 p) (g : Image K j p s) :
    EqualRank s.1 s.2 ∧ R5Global.Atom s.1 ∧ (cut p j).2 < s.2 ∧ s.2 < p.2 := by
  obtain ⟨_,d,h,rfl⟩ := g;exact point a d h

theorem window_iff (a : Roof K j 0 p) (e : EqualRank s.1 s.2) : Window K j 0 s p ↔
    (cut p j).2 < s.2 ∧ s.2 < p.2 := by
  have r := (a.good.pre a.wide).rank
  rw [← lt r e,← lt e a.good.rank]
  constructor
  · intro h
    have t : (cut p j).1 ≤ s.1 := h.low
    refine ⟨t.lt_of_ne ?_,h.high⟩
    intro f
    have q := h.long
    have z : (cut p j).1.length = j+2 := prefix_len a
    rw [f] at z;omega
  rintro ⟨m,n⟩
  refine ⟨a,m.le,n,?_⟩
  by_contra! q
  have d := All.take_le n.le (j+2)
  rw [List.take_of_length_le q] at d;exact m.not_ge d

theorem Image.window (a : Roof K j 0 p) (g : Image K j p s) : Window K j 0 s p :=
  (window_iff a (g.spec a).1).mpr (g.spec a).2.2

theorem exponent {a b : Ordinal.{0}} (f : ω ^ a = a) (l : a < b) (m : IsPrincipal (· + ·) b) :
    ∃ d, 0 < d ∧ d ≤ b ∧ b = a * ω ^ d := by
  obtain ⟨x,r⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp m).resolve_left
    (ne_of_gt (lt_of_le_of_lt bot_le l))
  change ω ^ x = b at r
  have v : a < x := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp (f.trans_lt (l.trans_eq r.symm))
  have h := Ordinal.add_sub_cancel_of_le v.le
  refine ⟨x-a,?_,(Ordinal.sub_le_self _ _).trans ((Ordinal.right_le_opow _ one_lt_omega0).trans_eq r),?_⟩
  · apply lt_of_le_of_ne zero_le
    intro e;rw [← e,add_zero] at h;exact v.ne h
  rw [R5Global.Power.power_eq f,h,r]

theorem whole_iff (a : Window K j 0 s p) (e : EqualRank s.1 s.2) :
    Image K j p s ↔ R5Global.Atom s.1 := by
  refine ⟨fun m => (m.spec a.roof).2.1,fun d => ?_⟩
  obtain ⟨y,x,rfl,_⟩ := a.roof.good
  obtain ⟨v,z,h,k,g⟩ := e
  obtain ⟨b,c⟩ := (window_iff a.roof ⟨_,_,h,k,g⟩).mp a
  obtain ⟨w,r,_⟩ := ground a.roof
  rw [r,← k] at b
  rw [← k] at c
  rw [← h,R5Global.atom_iff,g] at d
  obtain ⟨o,o0,f,l⟩ := exponent (base a.roof).2.2.fixed.fixed ((Nest.rank_lt z _).mpr b) d.2
  have u := f.trans_lt ((Nest.rank_lt x _).mpr c)
  obtain ⟨v',t,i,j'⟩ := Short.exists K o0 (u.trans ((Nest.rank_lt _ _).mpr (All.double a.roof.good).below))
  have q := i.trans_lt u
  obtain ⟨w',z',m,n,y',_⟩ := whole_rank a.roof j'.1 q
  rw [i,← l] at y'
  obtain rfl := Anchor.eq_rank y'
  have t' : v = w' := (typein_inj OmegaY.PTO.Before).mp (g.trans n.symm)
  exact ⟨_,j'.1,(Nest.rank_lt _ _).mp q,m.trans (Prod.ext (t' ▸ h) k) |>.symm⟩

theorem whole_ordinary (a : Window K j 0 (raw v z) p) (e : rho v = R z) :
    Image K j p (raw v z) ↔ R5Global.Ordinary.Clean z := by
  rw [whole_iff a ⟨v,z,rfl,rfl,e⟩,R5Global.Ordinary.clean_iff]
  change R5Global.Atom v.val.val ↔ _
  rw [R5Global.atom_iff,e]

end
end R5Series.Figure.Gate.Zero
