import R5SeriesFigureFallRange

/-! 对单出口像与其后第一个 ε 点之间的任意目标，原截点正好读回原单出口像。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank)
open Affine (num)
open BTBMS (Forest)
open R5PointAnchor (code)
variable {K j r a m n : ℕ} {p q s t : Data}

structure Mark (K j r : ℕ) (p s : Data) : Prop where
  roof : Roof K j r p
  pos : 0 < r
  occ : Occupied K j r p s

namespace Mark

theorem limit (b : Mark K j r p s) : Floor K s := floor b.roof b.pos b.occ

theorem short (b : Mark K j r p s) : Short K s ∧ Short K (four s) := Fall.short b.roof b.pos b.occ

theorem height (b : Mark K j r p s) : 4 < num p.1 (r+2) + 1 := by
  have l := b.roof.positive b.pos;rw [b.roof.digits] at l;omega

theorem expansion (b : Mark K j r p s) : ∃ t : Data, Occupied K j r p t ∧
    t.1 = s.1 ++ [num p.1 (r+2)+1] ∧ (cols t) = cols s ++ [R5PointAnchor.bare (r+1)] := by
  obtain ⟨f,h,q,g,l,rfl⟩ := b
  obtain ⟨y,x,rfl,k⟩ := anchor f h
  obtain ⟨u,z,rfl,m⟩ := g
  have g : Index K (raw u z) := ⟨_,_,rfl,m⟩
  have w : Short K (raw u z) := ⟨g,l.trans (All.double f.good).below⟩
  obtain ⟨v,d,t,_⟩ := Zero.real w.bump
  have e : Occupied K j r (raw y x) (pack j r (raw y x) (bump (raw u z))) :=
    ⟨_,w.bump.1,under_bump f h g l,rfl⟩
  refine ⟨_,e,?_,?_⟩
  · have z := (Zero.lower w).1
    have c := f.positive h
    rw [f.digits] at c
    simp only [pack,bump,Affine.step,List.drop_append_of_le_length z.le,List.map_append,List.map_singleton,
      List.append_assoc,f.digits,show 2+(num (raw y x).1 (r+2)+2)-3 = num (raw y x).1 (r+2)+1 by omega]
  rw [t,cols,cols,pack,pack,raw,raw,raw,place_code k d,place_code k z,
    last_blank (Zero.bump_rank t),Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]

theorem extension (b : Mark K j r p s) : ∃ t : Data, EqualRank t.1 t.2 ∧
    t.1 = s.1 ++ [num p.1 (r+2)+1] ∧ (cols t) = cols s ++ [R5PointAnchor.bare (r+1)] := by
  obtain ⟨_,d,t⟩ := b.expansion;exact ⟨_,(d.matched b.roof b.pos).rank,t⟩

theorem window (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (four s).2) :
    Window K j r t p ∧ Rest r (num p.1 (r+2)+1) s t := by
  obtain ⟨y,d,f,c⟩ := b.extension
  obtain ⟨m,n⟩ := b.limit.matched
  have z : (four s).2 < y.2 := (lt n.rank d).mp (by rw [f];exact lower _ b.height)
  have g := between m.rank e d l (u.trans_lt z) f c
  have w := b.occ.window b.roof b.pos
  exact ⟨⟨b.roof,w.low.trans ((lt m.rank e).mpr l).le,
    (lt e b.roof.good.rank).mpr (u.trans_lt (low b.roof b.pos b.occ)),w.long.trans g.word⟩,g⟩

theorem sync (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (four s).2) :
    Window K j r t p ∧ Rest r (num p.1 (r+2)+1) s t ∧ spanY t.1 = s.1.length ∧
    spanB t.2 = width s ∧ slice t = s := by
  obtain ⟨w,v⟩ := b.window e l u
  obtain ⟨d,f⟩ := b.occ.clear b.roof b.pos
  have z := b.occ.window b.roof b.pos
  obtain ⟨g,h⟩ := v.partial_span d f z.long.le (z.width_gt b.limit.matched.1.rank).le
  obtain ⟨x,y⟩ := w.edges e b.pos
  rw [g] at x;rw [h] at y
  refine ⟨w,v,x,y,?_⟩
  rw [slice,x,y,v.left];refine Prod.ext rfl ?_
  apply All.cols_inj (p:=cut t (width s)) (q:=s);rw [cols_cut,v.right]

theorem local_sync (b : Mark K j r p s) (e : Index K t) (l : s.2 < t.2) (u : t.2 ≤ (four s).2) :
    Zero.Located K j r t p ∧ Rest r (num p.1 (r+2)+1) s t ∧ spanY t.1 = s.1.length ∧
    spanB t.2 = width s ∧ slice t = s := by
  obtain ⟨v,z,rfl,d⟩ := e
  have e : Index K (raw v z) := ⟨_,_,rfl,d⟩
  obtain ⟨y,a⟩ := R5WEquality.iso.surjective z
  have m : EqualRank y.val.val z.val.val := ⟨_,_,rfl,rfl,by rw [← a,R5HighIntegrate.rank]⟩
  obtain ⟨wr,w,_,h,o⟩ := b.sync (t:=raw y z) m l u
  have f := Zero.lift_window e wr m
  obtain ⟨x,_,n⟩ := f.both e
  have v0 := b.limit.matched
  have l' := (lt v0.1.rank n).mp ((b.short.1.1.lt e).mpr l)
  have u' := le_of_not_gt fun d => u.not_gt ((b.short.2.1.lt e).mp ((lt v0.2.rank n).mpr d))
  obtain ⟨_,w',g,_,i⟩ := b.sync (t:=(v.val.val,x)) n l' u'
  exact ⟨f,⟨w'.left,w.right,w'.word,w'.digit,w.width,w.col⟩,g,h,
    Prod.ext (by have a0 := congrArg Prod.fst i;exact a0) (by have a0 := congrArg Prod.snd o;exact a0)⟩

theorem not_old (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (four s).2) :
    Refused R5Translator.chambers t := by
  obtain ⟨w,v,g,_⟩ := b.sync e l u
  apply refused _ e
  intro d
  have r := (Zero.success_iff _).mpr ((Zero.graph _ _).mp d)
  exact (g.trans_lt v.word).ne (((Zero.positive_exact w e b.pos).mp r).1.whole b.roof b.pos).1

end Mark
end R5Series.Figure.Gate.Fall
