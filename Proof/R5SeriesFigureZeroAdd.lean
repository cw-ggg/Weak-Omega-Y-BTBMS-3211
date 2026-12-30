import R5SeriesFigureZeroLink

/-! 局部指数中，连通首项后可接入任意受界的指标。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Global.Level (Slice)
open R5Global.Exponents (Shift)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {K i : ℕ} {u v w : GeneratedExpr} {z t x : Cut} {p q : Data}

def add (p q : Data) : Data := (p.1 ++ q.1.drop 2,R5Global.plus p.2 q.2)

noncomputable section

theorem weak_add (a : Short K (raw v z)) (c : Clean v.val.val) (b : Index K (raw u t)) (l : R t < R z * ω) :
    ∃ w : GeneratedExpr, Slice K (board w) ∧ w.val.val = v.val.val ++ u.val.val.drop 2 ∧
      wt 2 (board w) = R z + R t := by
  obtain ⟨y,h,f,e,g,_,r⟩ := live a c
  rw [← r,wt_limit g f le_rfl] at l
  obtain ⟨n,s⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨_,_,k,o⟩ := (Shift.seed h f g n).descend s.le
  obtain ⟨u',rfl⟩ := k.source.real
  obtain ⟨w,rfl⟩ := k.target.real
  obtain rfl := identified k.source b o
  have m : OmegaY.Expansion.Dynamics.take w.val (board v).n = v.val := by
    apply code_injective;rw [code_take];exact k.head.trans e
  refine ⟨w,k.target,(List.take_append_drop (board v).n w.val.val).symm.trans
    (congrArg₂ List.append (congrArg Subtype.val m) k.words),?_⟩
  rw [k.rank,e,(slice a).2.1,o]

theorem below (a : Short K (raw v z)) (c : Clean v.val.val) (b : Index K (raw u t)) :
    R t < R z * ω ↔ u.val.val < v.val.val ++ [3] := by
  obtain ⟨y,h,_,_,_,e,r⟩ := live a c
  rw [← e,← R5Global.less,← core y,h.rank,b.info.2,r]
  exact ((isNormal_mul_right (root_positive K)).strictMono.lt_iff_lt.trans
    (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt).symm

theorem interval (a : Short K (raw v z)) (c : Clean v.val.val) (b : Short K (raw u t))
    (h : R z < R t) (l : R t < R z * ω) :
    ∃ w x, Short K (raw w x) ∧ R x < R t ∧ R t = R z + R x ∧ u.val.val = v.val.val ++ w.val.val.drop 2 := by
  have pos : 0 < R t - R z := by
    apply lt_of_le_of_ne bot_le
    intro i
    change 0 = R t - R z at i
    exact h.ne (by simpa only [← i,add_zero] using Ordinal.add_sub_cancel_of_le h.le)
  have k := (Ordinal.sub_le_self (R t) (R z)).trans_lt ((Nest.rank_lt _ _).mpr b.2)
  obtain ⟨w,x,e,m⟩ := Short.exists K pos k
  have f := e.trans_le (Ordinal.sub_le_self (R t) (R z))
  have r : R t = R z + R x := by rw [e,Ordinal.add_sub_cancel_of_le h.le]
  obtain ⟨y,d,q,g⟩ := weak_add a c m.1 (f.trans_lt l)
  obtain rfl := identified d b.1 (g.trans r.symm)
  refine ⟨_,_,m,f.lt_of_ne ?_,r,q⟩
  intro j
  obtain rfl := Anchor.eq_rank j
  have t : w = y := Subtype.ext (Subtype.ext ((m.1.equal b.1).mpr rfl))
  subst w
  have s := congrArg List.length q
  rw [List.length_append,List.length_drop] at s
  have z' : 2 < v.val.val.length := (lower a).1
  omega

theorem separated (a : Short K (raw v z)) (c : Clean v.val.val) (b : Short K (raw u t))
    (d : Clean u.val.val) (h : R z < R t) : R z * ω ≤ R t := by
  by_contra! l
  obtain ⟨w,x,m,_,_,q⟩ := interval a c b h l
  have j : 2 < v.val.val.length := (lower a).1
  have k : 2 < w.val.val.length := (lower m).1
  have g : Affine.num w.val.val 2 = 2 := (lower m).2.1
  apply clear_iff.mp d _ j (by rw [q,List.length_append,List.length_drop];omega)
  rw [q,Affine.num,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_drop,Nat.add_zero];exact g

end
end R5Series.Figure.Gate.Zero
