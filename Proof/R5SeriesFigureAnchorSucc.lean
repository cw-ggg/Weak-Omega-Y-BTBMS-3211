import R5SeriesFigureAnchorCover

/-! 同一上界下相邻的两个指标。两侧各自多一项，未要求弱词长度等于普通列数加二。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate
open R5WReselectReview (Cut)
open R5PointAnchor (code child bare smaller)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Translator (EqualRank)
open Nest (Matched Level)
open Affine (num num_take)
open Ordinal
noncomputable section
variable {K j r i : ℕ} {y v d u : GeneratedExpr} {x t z b : Cut} {p q s : Data}

def Occupied (K j r : ℕ) (p s : Data) := ∃ q, Index K q ∧ q.2 < p.2 ∧ s = pack j r p q

theorem Occupied.matched (a : Occupied K j r p s) (f : Roof K j r p) (h : 0 < r) :
    Matched K s := by
  obtain ⟨_,q,l,rfl⟩ := a;exact (occupy f h q l).1

namespace Anchor

theorem put (a : Anchor K j r y x) (g : 0 < R z) (h : R z < R x) (e : code t = a.out z) :
    ∃ u, Occupied K j r (raw y x) (raw u t) ∧ Level K (board u) t ∧
      Layer.After (board u) (j+2) (r+2) ∧ wt (j+2) (board u) = R z ∧
      u.val.val.take (j+2) = y.val.val.take (j+2) := by
  obtain ⟨v,u,t',b,c,o,_,m⟩ := a.place g h
  obtain rfl : t' = t := R5PointAnchor.code_inj (o.trans e.symm)
  have w : 2 < (board v).n := lt_of_not_ge fun l => g.ne ((wt_empty l).symm.trans m)
  exact ⟨u,⟨_,b,(Nest.rank_lt _ _).mp h,Prod.ext (a.mount c w).symm
    (R4Validity.enc_injective (o.trans (place_code a z).symm))⟩,a.result c w m o,
    c.exit,c.rank.symm.trans m,a.front c w⟩

theorem previous (a : Anchor K j r y x) (m : Layer.After (board u) (j+2) (r+2))
    (f : Level K (board u) t) (n : u.val.val.take (j+2) = y.val.val.take (j+2))
    (l : j+2 ≤ i) (w : (board u).n = i+1) (h : wt (j+2) ((board u).take i) = R z)
    (e : code b = a.out z) : ∃ v, v.val.val = u.val.val.take i ∧ Level K (board v) b := by
  let v : GeneratedExpr := ⟨OmegaY.Expansion.Dynamics.take u.val i,by
    obtain ⟨n,g⟩ := u.property;exact ⟨n,g.trans (OmegaY.Expansion.Dynamics.path_take _ _)⟩⟩
  obtain ⟨P,k,g⟩ := a.site
  have c : ((board u).take i).take (j+2) = (board y).take (j+2) := by
    have o : OmegaY.Expansion.Dynamics.take u.val (j+2) = OmegaY.Expansion.Dynamics.take y.val (j+2) := Subtype.ext n
    rw [take_take _ l,board,board,← code_take,← code_take,o]
  have s := Grid.Trace.part (A:=(board u).take i) (by rw [take_n,w];omega : j+2 ≤ ((board u).take i).n)
    (by rw [c];exact k) (m.take _) g h
  have t := a.wide
  refine ⟨v,rfl,?_⟩
  rw [show board v = (board u).take i from code_take _ _]
  exact ⟨by rw [take_take _ (by omega),f.front],s.chain,f.attached.take _,Grid.solve _ s (by rw [e,out,Socket.out_cols])⟩

theorem sequential (a : Anchor K j r y x) (g : 0 < R z) (h : R z < R x) (e : code t = a.out z)
    {w : TBMS.Native.Expr} (m : code z = w.snoc .nil) (c : code b = a.out (child z 0)) (d : 0 < R (child z 0)) :
    ∃ v u : GeneratedExpr, Occupied K j r (raw y x) (raw v b) ∧ EqualRank u.val.val t.val.val ∧
      u.val.val = v.val.val ++ [num y.val.val (r+2)+1] ∧ (code t).columns = (code b).columns ++ [R5PointAnchor.bare (r+1)] := by
  obtain ⟨u,_,l,o,f,n⟩ := a.put g h e
  obtain ⟨i,h',w',k,p⟩ := o.succ (f.trans (R5PointAnchor.rank_last m))
  obtain ⟨v,b',q⟩ := a.previous o l n h' w' k c
  obtain ⟨v',b1,q',_⟩ := a.put d ((smaller (x:=z) (by simp [m]) 0).trans h) c
  have be : EqualRank v.val.val b.val.val := ⟨_,_,rfl,rfl,q.rank⟩
  have be' : EqualRank v'.val.val b.val.val := ⟨_,_,rfl,rfl,q'.rank⟩
  have z1 : raw v b = raw v' b := Prod.ext ((be.identify be').mpr rfl) rfl
  refine ⟨v,u,z1.symm ▸ b1,⟨_,_,rfl,rfl,l.rank⟩,?_,?_⟩
  · have rw' : u.val.val.length = i+1 := (code_n _).symm.trans w'
    have z := a.earlier
    have value := Affine.base (s:=u.val) (d:=r+2) rw' (by omega) p
    rw [← num_take _ (by omega : r+2 < j+2),n,num_take _ (by omega)] at value
    rw [b',← value,← All.take_digit (by omega : i < u.val.val.length),← rw',List.take_length]
  rw [e,c,out,out,R5PointAnchor.drop _ m,m,Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]

end Anchor
end
end R5Series.Figure.Gate
