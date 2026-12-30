import R5SeriesFigureFallOrd

/-! 在单出口后的下一个 ε 点以前，整秩主项仍按指数的吸收界分别拼接。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Fall
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Translator (EqualRank)
open OmegaY.PTO (rho b)
open Ordinal
open scoped Ordinal
variable {K j r a m n : ℕ} {y v u w : GeneratedExpr} {x z t d : Cut} {p q s : Data}

def enter (s t : List ℕ) := if t < s ++ [3] then s ++ t.drop 2 else t

def whole (s q : Data) : Data := (enter s.1 q.1,powerB s.2 q.2)

def raise (s q : Data) : Data := (s.1 ++ (q.1.drop 2).map Nat.succ,powerB s.2 q.2)

noncomputable section

theorem Step.ground (k : Step K v z y x) (l : x.val.val < (Ord.V (K+1) 2).val.val) :
    Short K (raw v z) ∧ Zero.Clean v.val.val := by
  have p : Nest.Matched K (raw v z) := ⟨_,_,rfl,k.base⟩
  have h : R z < R x := by
    have e := R5PointAnchor.smaller (x:=x) (by rw [k.col];simp) 0
    rwa [R5PointAnchor.double_zero k.col k.base.fixed.ready] at e
  have d : Short K (raw v z) := ⟨.matched p,((Nest.rank_lt _ _).mp h).trans l⟩
  exact ⟨d,Zero.fixed_clean d p⟩

theorem Step.insert (k : Step K v z y x) (l : x.val.val < (Ord.V (K+1) 2).val.val)
    (a : Index K (raw u t)) : ∃ w : GeneratedExpr, w.val.val = enter v.val.val u.val.val ∧
      rho w = R z * ω ^ R t := by
  obtain ⟨m,c⟩ := k.ground l
  have h := k.base.fixed.fixed
  have o := (root_positive _).trans k.base.upper
  have b0 : b (K+2) + R z = R z := by
    have r : IsPrincipal (· + ·) (R z) := h ▸ isPrincipal_add_omega0_opow _
    exact r.add_eq_right k.base.upper
  have g : b (K+2) * ω ^ (R z + R t) = R z * ω ^ R t := by
    rw [R5Global.Power.power_eq (fixed (by omega : 1 ≤ K+2)),← add_assoc,b0,opow_add,h]
  rw [enter]
  split
  · next r =>
    obtain ⟨w,s,q,f⟩ := Zero.weak_add m c a ((Zero.below m c a).mpr r)
    exact ⟨w,q,by rw [← core,s.rank,f];exact g⟩
  next r =>
    rw [Zero.absorb o (le_of_not_gt (mt (Zero.below m c a).mp r))] at g
    exact ⟨u,rfl,a.info.2.trans g⟩

theorem Step.whole (k : Step K v z y x) (l : x.val.val < (Ord.V (K+1) 2).val.val)
    (a : Index K (raw u t)) (h : R t < R x) :
    ∃ w d, Fall.whole (raw v z) (raw u t) = raw w d ∧ rho w = R d ∧
      R d = R z * ω ^ R t ∧ R z < R d ∧ R d < R x := by
  obtain ⟨w,e,f⟩ := k.insert l a
  obtain ⟨d,g,m,r⟩ := k.ordinary h
  have o := (root_positive _).trans k.base.upper
  have w0 := (isNormal_mul_right o).strictMono ((isNormal_opow one_lt_omega0).strictMono a.info.1)
  exact ⟨_,_,Prod.ext e.symm g,f.trans m.symm,m,by rw [m];simpa using w0,r⟩

theorem Floor.step (f : Floor K s) : ∃ v z y x, s = raw v z ∧ four s = raw y x ∧ Step K v z y x := by
  obtain ⟨_,_,rfl,g⟩ := f
  obtain ⟨_,_,k⟩ := g.step;exact ⟨_,_,_,_,rfl,k.eq,k⟩

theorem point (f : Floor K s) (l : (four s).2 < (Ord.V (K+1) 2).val.val)
    (a : Index K q) (h : q.2 < (four s).2) :
    let p := whole s q
    EqualRank p.1 p.2 ∧ R5Global.Atom p.1 ∧ s.2 < p.2 ∧ p.2 < (four s).2 := by
  obtain ⟨v,z,y,x,rfl,e,k⟩ := f.step
  obtain ⟨u,t,rfl,d⟩ := a
  rw [e] at h l
  obtain ⟨w,m,b,c,b0,u0,r⟩ := k.whole l (u:=u) (t:=t) ⟨_,_,rfl,d⟩ ((Nest.rank_lt _ _).mpr h)
  dsimp only;rw [b,e]
  refine ⟨⟨_,_,rfl,rfl,c⟩,(R5Global.atom_iff w).mpr ?_,(Nest.rank_lt _ _).mp u0,(Nest.rank_lt _ _).mp r⟩
  rw [c,b0,R5Global.Power.power_eq k.base.fixed.fixed]
  exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩

end
end R5Series.Figure.Gate.Fall
