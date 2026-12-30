import R5SeriesFigureFall

/-! 每个完整单出口后都有一个同根双头。先取指标后继，再沿公开父列下降。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Fall
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level)
noncomputable section
variable {K j r a m n : ℕ} {y v u b : GeneratedExpr} {x z t d : Cut} {p q s : Data}

structure Base (K : ℕ) (v : GeneratedExpr) (z : Cut) : Prop where
  level : Level K (board v) z
  trace : ∃ P, Trace (board v) (code z).columns P ∧ P 2 0
  double : Double K (board v) (code z).columns 2 2 0 0

def Floor (K : ℕ) (s : Data) := ∃ v z, s = raw v z ∧ Base K v z

theorem mount (k : Anchor K j r y x) (e : code t = k.out z) (g : 0 < R z) (l : R z < R x) :
    ∃ v, Occupied K j r (raw y x) (raw v t) ∧ Base K v t := by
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
  have len : (board v).n = i := by rw [z0,take_n,j0,min_eq_left (by omega)]
  have eq : (board v).take (j+2) = (board y).take (j+2) := by
    rw [z0,take_take _ r0]
    change (OmegaY.Normalization.Scale.code u.val).take _ = (OmegaY.Normalization.Scale.code y.val).take _
    rw [← code_take,← code_take];exact congrArg OmegaY.Normalization.Scale.code (Subtype.ext n)
  obtain ⟨P,o0,g0⟩ := k.site
  have tr : Trace (board v) (code t).columns P := by
    rw [e,Anchor.out,Socket.out_cols]
    apply Trace.part (r0.trans_eq len.symm) (by rw [eq];exact o0) _ g0
    · rw [z0];exact t0
    rw [z0];exact c.take _
  have dr : code d = (code z).snoc .nil := last_blank h
  have ext : Single K (board v) (code t).columns (r+2) r := by
    refine ⟨board u,a,⟨⟨⟨u,rfl⟩,b.base,b.attached⟩,by rw [len,j0],by rw [len,z0]⟩,by rw [len];exact v0,?_⟩
    rw [o,e,Anchor.out,dr,Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]
  obtain ⟨h0,u0⟩ := ext.flatten tr g0 (by have := k.live;omega)
  obtain ⟨v',occ,w0,_⟩ := k.put g l e
  have d' : v.val.val = v'.val.val := (show R5Translator.EqualRank v.val.val t.val.val from
    ⟨_,_,rfl,rfl,b0.rank⟩).identify (show R5Translator.EqualRank v'.val.val t.val.val from
    ⟨_,_,rfl,rfl,w0.rank⟩) |>.mpr rfl
  obtain rfl : v = v' := Subtype.ext (Subtype.ext d')
  exact ⟨_,occ,b0,⟨_,tr,u0⟩,h0⟩

theorem floor (a : Roof K j r p) (g : 0 < r) (d : Occupied K j r p s) : Floor K s := by
  obtain ⟨y,x,rfl,k⟩ := anchor a g
  obtain ⟨q,c,h,rfl⟩ := d
  obtain ⟨v,z,rfl,f⟩ := c
  have h' := (Nest.rank_lt _ _).mpr h
  obtain ⟨_,_,t,_,_,e,_,_⟩ := k.place f.1 h'
  obtain ⟨u,b,m⟩ := mount k e f.1 h'
  have j0 : 0 < r := g
  have o : Occupied K j r (raw y x) (pack j r (raw y x) (raw v z)) := ⟨_,⟨_,_,rfl,f⟩,h,rfl⟩
  have l : (pack j r (raw y x) (raw v z)).2 = t.val.val :=
    R4Validity.enc_injective ((place_code k z).trans e.symm)
  exact ⟨u,t,Prod.ext (((o.matched a j0).rank.identify (b.matched a j0).rank).mpr l) l,m⟩

end
end R5Series.Figure.Gate.Fall
