import R5SeriesFigureAnchorRead

/-! 指标域覆盖末 8 以下的全部正序数。对后继封闭，原始数据只需在末尾加 2 和空列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate
open R5WReselectReview (Cut)
open R5PointAnchor (code child smaller increasing Live)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.PTO (rho b)
open Ordinal
open scoped Ordinal
open Affine (num)
variable {K j r i : ℕ} {p q s t : Data} {y v u : GeneratedExpr} {x z : Cut}

def bump (q : Data) : Data := (q.1 ++ [2],.node (q.2.cols ++ [[]]))

def unit (K : ℕ) : Data := ([1,K+4,2],.node [[]])

def Short (K : ℕ) (p : Data) := Index K p ∧ p.2 < (Ord.V (K+1) 2).val.val

noncomputable section

theorem cofinal (l : R z < R (Ord.V (K+1) 2)) : ∃ j r y x, Anchor K j r y x ∧ R z < R x := by
  obtain ⟨n,t⟩ := R5PointAnchor.cofinal l
  obtain ⟨q,a,u,v⟩ := Nest.Floor.extend (Reach.start (K:=K) n)
  have w := a.wide
  obtain ⟨y,x,rfl,m⟩ := anchor (show Roof K _ _ q from ⟨u.good,w,a.len,a.mark⟩) (by omega)
  have d : (seed K n).2 < (raw y x).2 := by
    apply lt_of_le_of_ne
    · exact (congrArg Prod.snd v.symm).trans_le (All.smaller _ _)
    intro e
    have b := a.len
    rw [Nest.Floor.wide,Nest.Floor.wide,← e] at b;omega
  rw [raw_seed] at d
  exact ⟨_,_,_,_,m,t.trans_lt ((Nest.rank_lt _ _).mpr d)⟩

theorem represent (g : 0 < R z) (l : R z < R (Ord.V (K+1) 2)) :
    ∃ v, Short K (raw v z) ∧ Attached (board v) 0 2 ∧
      (board v).take 2 = R5Series.base (K+2) ∧ wt 2 (board v) = R z := by
  obtain ⟨_,_,_,_,a,h⟩ := cofinal l
  obtain ⟨v,_,_,b,c,_,_,m⟩ := a.place g h
  exact ⟨_,⟨b,(Nest.rank_lt _ _).mp l⟩,c.attached,c.base,m⟩

theorem Short.exists (K : ℕ) {o : Ordinal.{0}} (g : 0 < o) (l : o < R (Ord.V (K+1) 2)) :
    ∃ v z, R z = o ∧ Short K (raw v z) := by
  obtain ⟨z,rfl⟩ := lowerAt l
  obtain ⟨v,d,_⟩ := represent g l;exact ⟨_,_,rfl,d⟩

theorem short_local (b : Nest.Local K p) (l : p.2 < (Ord.V (K+1) 2).val.val) : Short K p := by
  refine ⟨?_,l⟩
  obtain ⟨v,z,rfl,h⟩ := b
  refine ⟨_,_,rfl,(wt_pos (d:=2) (by have := h.wide;omega)).trans_eq h.eq,?_⟩
  rw [← core,wt_power (cross_zero _ _) (by decide : 0 < 2) h.attached,h.base,h.eq]
  rw [show wt 0 (R5Series.base (K+2)) = OmegaY.PTO.b (K+2) from core _]

theorem short_good (b : Good K p) : Short K p := ⟨Index.matched (level b),(All.double b).below⟩

theorem short_block (b : Nest.Block K true p) : Short K p := by
  obtain ⟨a,h⟩ := Nest.base_last K 0
  have u := (All.double h.good).below
  apply short_local b.inner
  cases b with
  | figure g => exact (All.double g.good).below
  | row m => exact (All.double (row_good _ _)).below
  | cap => exact (Nest.Power.cap_less a h.good.tier.1).trans u
  | ground => exact (Nest.Floor.lower a h.good.tier.1).trans u
  | @raise m _ t v => exact (Nest.Power.grow t.inner v).2.trans (All.double (row_good K m)).below
  | attach t v w l =>
    obtain ⟨k,g⟩ := t.path
    obtain rfl : k = K := g.good.tier.1.symm.trans v
    exact (Nest.inner_insert t v w.inner l).2.trans (All.double g.good).below

theorem increase (g : Live (code x)) (h : R z < R x) : Order.succ (R z) < R x := by
  obtain ⟨n,k⟩ := R5PointAnchor.cofinal h
  exact (Order.succ_le_iff.mpr (k.trans_lt (increasing g (Nat.lt_succ_self n)))).trans_lt (smaller g.ne _)

theorem last_blank (t : R x = Order.succ (R z)) : code x = (code z).snoc .nil := by
  rcases R5PointAnchor.split_word (code x) with f|⟨w,h⟩|h
  · exact ((zero_le.trans_lt (Order.lt_succ (R z))).ne ((R5PointAnchor.rank_nil f).symm.trans t)).elim
  · have r := Anchor.eq_rank (Order.succ_injective ((R5PointAnchor.rank_last h).symm.trans t))
    rw [← r,R5PointAnchor.drop _ h,h]
  exact ((increase h ((Order.lt_succ _).trans_eq t.symm)).ne t.symm).elim

end
end R5Series.Figure.Gate
