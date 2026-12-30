import R5SeriesFigureCycleDouble

/-! 完整单出口的强形式。保留全部较早公开点、最后一个闭段及其真实单头后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Exponents (Shift)
open Grid (Trace Stamp dbl)
open Layer (After Points)
open Fall (Over Single Step Double Mark)
open Wave (peak)
noncomputable section
variable {K j r a u : ℕ} {A B : Table} {v y w : GeneratedExpr} {z x t b d : Cut}
  {cs : List TBMS.Native.Column} {P : Points} {p s : Data}

structure Deck (K j r : ℕ) (v : GeneratedExpr) (t z : Cut) (cs : List TBMS.Native.Column) : Prop where
  level : Nest.Level K (board v) t
  live : 2 ≤ r
  early : r < j
  size : cs.length = j
  shape : Shape K ((board v).take (j+2)) cs
  after : After (board v) (j+2) (r+2)
  local_eq : wt (j+2) (board v) = R z
  pos : 0 < R z
  out : (code t).columns = Socket.run cs r (code z)
  next : Single K (board v) (code t).columns (r+2) r

theorem context (k : Anchor K j r y x) (e : code t = k.out z) (g : 0 < R z) (l : R z < R x) :
    ∃ v, Occupied K j r (raw y x) (raw v t) ∧ Deck K j r v t z ((code x).columns.take j) := by
  have w := increase k.active l
  obtain ⟨d,h⟩ := lowerAt w
  have g' := (g.trans (Order.lt_succ _)).trans_eq h.symm
  have l' := h.trans_lt w
  obtain ⟨_,_,a,_,_,o,_,_⟩ := k.place g' l'
  obtain ⟨u,_,b,c,m,n⟩ := k.put g' l' o
  obtain ⟨i,r0,j0,t0,v0⟩ := c.succ (m.trans h)
  obtain ⟨v,q,b0⟩ := k.previous c b n r0 j0 t0 e
  have z0 : board v = (board u).take i := by
    rw [board,board,← code_take];exact congrArg OmegaY.Normalization.Scale.code (Subtype.ext q)
  have eq : (board v).take (j+2) = (board y).take (j+2) := by
    rw [z0,take_take _ r0]
    change (OmegaY.Normalization.Scale.code u.val).take _ = (OmegaY.Normalization.Scale.code y.val).take _
    rw [← code_take,← code_take];exact congrArg OmegaY.Normalization.Scale.code (Subtype.ext n)
  have len : (board v).n = i := by rw [z0,take_n,j0,min_eq_left (by omega)]
  have ext : Single K (board v) (code t).columns (r+2) r := by
    refine ⟨board u,a,⟨⟨⟨u,rfl⟩,b.base,b.attached⟩,by rw [len,j0],by rw [len,z0]⟩,by rw [len];exact v0,?_⟩
    rw [o,e,Anchor.out,last_blank h,Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]
  obtain ⟨v',occ,w0,_⟩ := k.put g l e
  have d' : v.val.val = v'.val.val := (show R5Translator.EqualRank v.val.val t.val.val from
    ⟨_,_,rfl,rfl,b0.rank⟩).identify (show R5Translator.EqualRank v'.val.val t.val.val from
    ⟨_,_,rfl,rfl,w0.rank⟩) |>.mpr rfl
  obtain rfl : v = v' := Subtype.ext (Subtype.ext d')
  refine ⟨v,occ,b0,k.live,k.earlier,k.count,by rw [eq];exact k.shape.take k.wide,
    by rw [z0];exact c.take _,by rw [z0];exact t0,g,?_,ext⟩
  rw [e,Anchor.out,Socket.out_cols]

theorem deck (m : Mark K j r p s) : ∃ v t z cs, s = raw v t ∧ Deck K j r v t z cs := by
  obtain ⟨a,h,d⟩ := m
  obtain ⟨y,x,rfl,k⟩ := anchor a h
  obtain ⟨v,t,rfl,w⟩ := d.matched a h
  obtain ⟨q,c,g,z0⟩ := d
  obtain ⟨u,z,rfl,f⟩ := c
  have eq : code t = k.out z := by
    change R4Validity.enc (raw v t).2 = _
    rw [z0];exact place_code k z
  obtain ⟨v',o,k0⟩ := context k eq f.1 ((Nest.rank_lt _ _).mpr g)
  have n : v.val.val = v'.val.val :=
    (show R5Translator.EqualRank v.val.val t.val.val from ⟨_,_,rfl,rfl,w.rank⟩).identify
      (o.matched a h).rank |>.mpr rfl
  obtain rfl : v = v' := Subtype.ext (Subtype.ext n);exact ⟨_,_,_,_,rfl,k0⟩

namespace Deck
variable (k0 : Deck K j r v t z cs)
include k0

theorem long : j+2 < (board v).n := by
  exact lt_of_not_ge fun w => k0.pos.ne ((wt_empty w).symm.trans k0.local_eq)

theorem trace : ∃ P, Trace (board v) (code t).columns P ∧ ∀ {i}, Public i → i < j → P (i+2) i := by
  obtain ⟨P,c,e⟩ := k0.shape.trace
  have h : ∀ {i}, Public i → i < j → P (i+2) i := fun a l => e a (l.trans_eq k0.size.symm)
  rw [k0.out];exact ⟨P,Trace.part k0.long.le c k0.after (h (.inr k0.live) k0.early) k0.local_eq,h⟩

end Deck
end
end R5Series.Figure.Gate.Cycle
