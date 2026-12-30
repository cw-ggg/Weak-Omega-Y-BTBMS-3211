import R5SeriesFigureZeroFactor

/-! 零父号窗口中的整秩主项。以删末列点为底，同一个幂式对应两种弱词拼接。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Translator (EqualRank)
open OmegaY.PTO (rho b)
open Ordinal
open scoped Ordinal
variable {K i j : ℕ} {u v w y : GeneratedExpr} {z t x : Cut} {p q f : Data}

def enterY (j : ℕ) (s v : List ℕ) :=
  if v < s.take (j+2) ++ [3] then s.take (j+2) ++ v.drop 2 else v

def whole (j : ℕ) (p q : Data) : Data := (enterY j p.1 q.1,placeB j 0 p.2 q.2)

noncomputable section

theorem ground (a : Roof K j 0 (raw y x)) :
    ∃ v, cut (raw y x) j = raw v (child x 0) ∧ Short K (raw v (child x 0)) ∧ Clean v.val.val := by
  have s := a.good.pre a.wide
  obtain ⟨v,t,e,m⟩ := s
  have eq : (code t).columns = (code x).columns.take j :=
    (congrArg cols e.symm).trans (cols_cut _ _)
  obtain rfl : t = child x 0 := R5PointAnchor.code_inj (TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    (eq.trans (bar a).front))
  have d := short_good (show Good K (raw v (child x 0)) from ⟨_,_,rfl,m⟩)
  exact ⟨_,e,d,(clean_iff d).mpr (eq_level m).linked⟩

theorem absorb {a d : Ordinal.{0}} (u : 0 < a) (l : a * ω ≤ d) : a + d = d := by
  have m : a < a * ω := by simpa using (isNormal_mul_right u).strictMono one_lt_omega0
  have e := (R5Global.cap_principal _ u).add_eq_right m
  exact calc
    a+d = a+(a*ω+(d-a*ω)) := by rw [Ordinal.add_sub_cancel_of_le l]
    _ = d := by rw [← add_assoc,e,Ordinal.add_sub_cancel_of_le l]

theorem insert (a : Roof K j 0 (raw y x)) (d : Index K (raw u t)) :
    ∃ w : GeneratedExpr, w.val.val = enterY j y.val.val u.val.val ∧
      rho w = R (child x 0) * ω ^ R t := by
  obtain ⟨v,e,m,c⟩ := ground a
  have f : y.val.val.take (j+2) = v.val.val := congrArg Prod.fst e
  have z := (base a).2.2
  have h := z.fixed.fixed
  have o := (root_positive _).trans z.upper
  have k : b (K+2) + R (child x 0) = R (child x 0) := by
    have r : IsPrincipal (· + ·) (R (child x 0)) := h ▸ isPrincipal_add_omega0_opow _
    exact r.add_eq_right z.upper
  have g : b (K+2) * ω ^ (R (child x 0) + R t) = R (child x 0) * ω ^ R t := by
    rw [R5Global.Power.power_eq (fixed (by omega : 1 ≤ K+2)),← add_assoc,k,opow_add,h]
  rw [enterY,f]
  split
  · next r =>
    obtain ⟨w,s,q,l⟩ := weak_add m c d ((below m c d).mpr r)
    exact ⟨w,q,by rw [← core,s.rank,l];exact g⟩
  next r =>
    rw [absorb o (le_of_not_gt (mt (below m c d).mp r))] at g
    exact ⟨u,rfl,d.info.2.trans g⟩

theorem whole_rank (a : Roof K j 0 (raw y x)) (d : Index K (raw u t)) (h : R t < R x) :
    ∃ w z, whole j (raw y x) (raw u t) = raw w z ∧ rho w = R z ∧
      R z = R (child x 0) * ω ^ R t ∧ R (child x 0) < R z ∧ R z < R x := by
  obtain ⟨w,e,l⟩ := insert a d
  obtain ⟨z,f,g,k⟩ := place (bar a) h
  refine ⟨w,z,Prod.ext e.symm f,l.trans g.symm,g,?_,k⟩
  have r := (root_positive _).trans (base a).2.2.upper
  have m := (isNormal_mul_right r).strictMono ((isNormal_opow one_lt_omega0).strictMono d.info.1)
  rw [g];simpa using m

theorem point (a : Roof K j 0 p) (d : Index K q) (h : q.2 < p.2) :
    let s := whole j p q
    EqualRank s.1 s.2 ∧ R5Global.Atom s.1 ∧ (cut p j).2 < s.2 ∧ s.2 < p.2 := by
  obtain ⟨y,x,rfl,_⟩ := a.good
  obtain ⟨u,t,rfl,b⟩ := d
  obtain ⟨v,e,_⟩ := ground a
  obtain ⟨w,z,r,c,g,l,k⟩ := whole_rank a (u:=u) (t:=t) ⟨_,_,rfl,b⟩ ((Nest.rank_lt _ _).mpr h)
  dsimp only;rw [r,e]
  refine ⟨⟨w,z,rfl,rfl,c⟩,(R5Global.atom_iff w).mpr ?_,(Nest.rank_lt _ _).mp l,(Nest.rank_lt _ _).mp k⟩
  rw [c,g,R5Global.Power.power_eq (base a).2.2.fixed.fixed]
  exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩

end
end R5Series.Figure.Gate.Zero
