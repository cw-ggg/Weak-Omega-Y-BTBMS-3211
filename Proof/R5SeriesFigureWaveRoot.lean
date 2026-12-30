import R5SeriesFigureWave

/-! 由完整单出口取得一处可以复制至少两列的双零父号公开位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Wave
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level)
open Fall (Single Double Mark)
noncomputable section
variable {K j r a u : ℕ} {y v : GeneratedExpr} {x z t : Cut} {p q s : Data}
  {A B : Table} {P : Points} {cs : List TBMS.Native.Column}

structure Root (K : ℕ) (A : Table) (cs : List TBMS.Native.Column) (a u : ℕ) : Prop where
  wide : 2 < a
  long : a+1 < A.n
  stamp : Stamp A a 2 2
  col : cs[u]? = some (dbl 0 0)
  edge : A G a (a+1)
  link : Link cs u
  above : Single K A cs a u

theorem next_edge (b : Single K B cs a u) (w : a+1 < B.n) : B G a (a+1) := by
  obtain ⟨A,x,h,p,_⟩ := b
  apply (h.same w).mpr
  obtain ⟨y,rfl⟩ := h.slice.real
  by_contra d
  obtain ⟨i,_,l,m,_⟩ := code_order y.val w (Nat.lt_succ_self _) p.bit d
  omega

theorem bottom (t : Trace B cs P) (b : Single K B cs a u) (d : P a u) (l : 2 < a)
    (w : a+1 < B.n) : ∃ i v, Root K B cs i v := by
  induction a using Nat.strong_induction_on generalizing u with
  | h a ih =>
    obtain ⟨_,_,i,m,v,z,f,k,g,e,o,n⟩ := ((t.info d).2.2).resolve_left (fun h => l.ne' h.1)
    rcases (t.info k).2.2 with ⟨rfl,rfl⟩|⟨h,_⟩
    · obtain rfl : m = 2 := f.order.antisymm f.root
      obtain rfl : z = 0 := unique t g k
      have y := next_edge b w
      exact ⟨_,_,l,w,f,e,y,link t d l y,b⟩
    obtain ⟨A,x,c,y,h0⟩ := b
    obtain ⟨v',n'⟩ := Fall.front_column (Grid.bare_repetition h0 e o n)
    have q : Double K B cs i m v z := ⟨_,_,c.lower y l.le,Stamp.pop y (f.same (c.same y.left)),n'⟩
    have k0 := Table.lt f.low
    exact ih i k0 (q.flatten t g).1.drop k h (by omega)

theorem origin (k : Anchor K j r y x) (e : code t = k.out z) (g : 0 < R z) (l : R z < R x) :
    ∃ v, Occupied K j r (raw y x) (raw v t) ∧ ∃ i u, Root K (board v) (code t).columns i u := by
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
  have ext : Single K (board v) (code t).columns (r+2) r := by
    refine ⟨board u,a,⟨⟨⟨u,rfl⟩,b.base,b.attached⟩,by rw [len,j0],by rw [len,z0]⟩,by rw [len];exact v0,?_⟩
    rw [o,e,Anchor.out,last_blank h,Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]
  have long : j+2 < i := lt_of_not_ge fun d => g.ne ((wt_empty (by rw [take_n];omega)).symm.trans t0)
  obtain ⟨v',occ,w0,_⟩ := k.put g l e
  have d' : v.val.val = v'.val.val := (show R5Translator.EqualRank v.val.val t.val.val from
    ⟨_,_,rfl,rfl,b0.rank⟩).identify (show R5Translator.EqualRank v'.val.val t.val.val from
    ⟨_,_,rfl,rfl,w0.rank⟩) |>.mpr rfl
  obtain rfl : v = v' := Subtype.ext (Subtype.ext d')
  exact ⟨_,occ,bottom tr ext g0 (by have := k.live;omega) (by have := k.earlier;omega)⟩

theorem root (b : Mark K j r p (raw v t)) : ∃ i u, Root K (board v) (code t).columns i u := by
  obtain ⟨a,h,d⟩ := b
  obtain ⟨y,x,rfl,k⟩ := anchor a h
  have w := d.matched a h
  obtain ⟨q,c,g,z0⟩ := d
  obtain ⟨u,z,rfl,f⟩ := c
  have eq : code t = k.out z := by
    change R4Validity.enc (raw v t).2 = _
    rw [z0];exact place_code k z
  obtain ⟨v',o,k0⟩ := origin k eq f.1 ((Nest.rank_lt _ _).mpr g)
  have n : v.val.val = v'.val.val := (w.rank.identify (o.matched a h).rank).mpr rfl
  obtain rfl : v = v' := Subtype.ext (Subtype.ext n);exact k0

end
end R5Series.Figure.Gate.Wave
