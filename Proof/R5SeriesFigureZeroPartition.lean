import R5SeriesFigureZeroPack

/-! 任何落在零父号普通区间中的正指标均可切成一个幂式首项和可选的加法余项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
variable {K i j : ℕ} {y u v w : GeneratedExpr} {x z t : Cut} {p q s : Data}

noncomputable section

theorem powered (a : Roof K j 0 (raw y x)) (e : Index K (raw v z)) (l : R (child x 0) < R z)
    (m : R z < R x) (g : IsPrincipal (· + ·) (R z)) : Occupied K j 0 (raw y x) (raw v z) := by
  obtain ⟨o,b,c,d⟩ := exponent (base a).2.2.fixed.fixed l g
  have u := c.trans_lt m
  obtain ⟨v',t,i,j'⟩ := Short.exists K b (u.trans ((Nest.rank_lt _ _).mpr (All.double a.good).below))
  obtain ⟨w,z',f,r,k,_⟩ := power a j'.1 (i.trans_lt u)
  rw [i,← d] at k
  obtain rfl := Anchor.eq_rank k
  refine ⟨_,j'.1,(Nest.rank_lt _ _).mp (i.trans_lt u),?_⟩
  rw [f];exact Prod.ext ((e.equal r).mpr rfl) rfl

theorem occupied_iff (a : Roof K j 0 p) (d : Index K s) (l : (cut p j).2 < s.2) (h : s.2 < p.2) :
    Occupied K j 0 p s ↔ Clean s.1 := by
  obtain ⟨y,x,rfl,_⟩ := a.good
  obtain ⟨v,z,rfl,e⟩ := d
  have d : Index K (raw v z) := ⟨_,_,rfl,e⟩
  obtain ⟨_,m,_⟩ := ground a
  rw [m] at l
  rw [show (raw v z).1 = v.val.val from rfl,principal_iff (small a d h)]
  refine ⟨?_,powered a d ((Nest.rank_lt _ _).mpr l) ((Nest.rank_lt _ _).mpr h)⟩
  rintro ⟨_,⟨u,t,rfl,g⟩,f,q⟩
  obtain ⟨_,_,b,_,k,_⟩ := power a (v:=u) (z:=t) ⟨_,_,rfl,g⟩ ((Nest.rank_lt _ _).mpr f)
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj (q.trans b)
  rw [k,R5Global.Power.power_eq (base a).2.2.fixed.fixed];exact isPrincipal_add_omega0_opow _

theorem split (a : Roof K j 0 p) (d : Index K s) (l : (cut p j).2 < s.2) (h : s.2 < p.2) :
    Occupied K j 0 p s ∨ ∃ q t, Short K q ∧ Short K t ∧ Fits q t ∧ s = add q t ∧
      (q = cut p j ∨ Occupied K j 0 p q) := by
  by_cases clean : Clean s.1
  · exact .inl ((occupied_iff a d l h).mpr clean)
  obtain ⟨q,t,b,c,f,rfl⟩ := (factor (small a d h)).mp clean
  right
  refine ⟨q,t,b,c,f,rfl,?_⟩
  have w := short_good (a.good.pre a.wide)
  have pclean : Clean (cut p j).1 := by
    obtain ⟨y,x,rfl,_⟩ := a.good
    obtain ⟨_,e,_,g⟩ := ground a;rw [e];exact g
  have s := (sum b c f).1
  have m : q.2 < (add q t).2 := by
    apply (b.1.lt s).mp
    have z : (add q t).1.take q.1.length = q.1 := List.take_left
    refine (z.symm.trans_le (pre_le _ _)).lt_of_ne ?_
    exact fun e => (sizes b c).2.2.1.ne (congrArg List.length e)
  rcases lt_trichotomy (cut p j).2 q.2 with u|u|u
  · exact .inr ((occupied_iff a b.1 u (m.trans h)).mpr f.1)
  · exact .inl (Prod.ext ((b.1.equal w.1).mpr u.symm) u.symm)
  exfalso
  generalize cut p j = r at w pclean u l
  obtain ⟨⟨v,z,rfl,e⟩,x⟩ := b
  obtain ⟨⟨v',z',rfl,e'⟩,x'⟩ := c
  obtain ⟨⟨y,t,rfl,g⟩,k⟩ := w
  have b : Short K (raw v z) := ⟨⟨_,_,rfl,e⟩,x⟩
  have c : Short K (raw v' z') := ⟨⟨_,_,rfl,e'⟩,x'⟩
  have w : Short K (raw y t) := ⟨⟨_,_,rfl,g⟩,k⟩
  have a0 := separated b f.1 w pclean ((Nest.rank_lt _ _).mpr u)
  have v0 := (below b f.1 c.1).mpr f.2
  obtain ⟨_,_,b0,_,f0⟩ := add_rank b f.1 c v0
  rw [b0] at l
  apply ((Nest.rank_lt _ _).mpr l).not_ge
  rw [f0];exact (principal w pclean) ((Nest.rank_lt _ _).mpr u) (v0.trans_le a0) |>.le

end
end R5Series.Figure.Gate.Zero
