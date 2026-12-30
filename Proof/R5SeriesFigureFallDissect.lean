import R5SeriesFigureFallRun

/-! 整个正父号窗口的局部配对也有相同的首个跌落前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank)
open Affine (num)
open BTBMS (Forest)
open R5Series.Figure.Gate.Zero (Located)
variable {K j r i n : ℕ} {p q s t : Data} {v : List ℕ}

theorem starts (a : Rest r (num p.1 (r+2)+1) s (v,t.2)) (m : Mark K j r p s) (d : Index K t)
    (e : EqualRank v t.2) : Rest r (num p.1 (r+2)+1) s t := by
  have g := m.limit.matched.1
  have l : s.1 < v := by
    refine (a.left.symm.trans_le (pre_le _ _)).lt_of_ne ?_
    exact fun h => a.word.ne (congrArg List.length h)
  have b := (lt g.rank e).mp l
  obtain ⟨w,f,h,c⟩ := m.expansion
  have u := f.matched m.roof m.pos
  have k : t.2 < w.2 := by
    obtain ⟨z,y,u⟩ := a.col
    apply (All.prior_iff _ _).mp
    apply All.before (i:=width s) (by rw [c,Figure.width,List.take_left];exact a.right) y
      (by rw [c,Figure.width,List.getElem?_concat_length]) u
  have l' := (m.short.1.1.lt d).mpr b
  have k' := (d.lt (Index.matched u)).mpr k
  obtain ⟨y,x,d0,_,_⟩ := d
  have r0 : EqualRank t.1 (R5WEquality.iso y).val.val :=
    ⟨_,_,(congrArg Prod.fst d0).symm,rfl,(R5HighIntegrate.rank R5WEquality.iso y).symm⟩
  have z := between (p:=(t.1,(R5WEquality.iso y).val.val)) g.rank r0 u.rank ((lt g.rank r0).mp l')
    ((lt r0 u.rank).mp k') h c
  exact ⟨z.left,a.right,z.word,z.digit,a.width,a.col⟩

theorem dissect (d : Index K t) (w : Located K j r t p) (g : 0 < r) :
    Mark K j r p (slice t) ∧ spanY t.1 = (slice t).1.length ∧ spanB t.2 = width (slice t) ∧
      (slice t = t ∨ Rest r (num p.1 (r+2)+1) (slice t) t) := by
  obtain ⟨v,b,e⟩ := w.right
  obtain ⟨u,k,o,h⟩ := b.dissect e g
  have a := w.left.roof
  rcases h with z|h
  · rw [z] at u o
    have f : Occupied K j r p t := (w.complete d g).2.mp o
    obtain ⟨i,m⟩ := f.whole a g
    have y : slice t = t := by
      rw [slice,i,m,List.take_length];exact Prod.ext rfl (All.full t le_rfl)
    rw [y];exact ⟨⟨a,g,f⟩,i,m,.inl rfl⟩
  have z := starts (t:=t) h ⟨a,g,u⟩ d e
  obtain ⟨c,f⟩ := u.clear a g
  have l := u.window a g
  obtain ⟨y,_⟩ := z.partial_span c f l.long.le (l.width_gt (u.matched a g).rank).le
  obtain ⟨x,v',e'⟩ := w.both d
  have m := (v'.edges e' g).1.trans y
  have t0 : slice t = slice (v,t.2) := by
    refine Prod.ext ?_ rfl
    change t.1.take (spanY t.1) = _;rw [m];exact z.left
  rw [t0];exact ⟨⟨a,g,u⟩,m,o,.inr z⟩

theorem lower_slice (a : Short K t) (w : Located K j r t p) (g : 0 < r) (h : spanY t.1 ≠ t.1.length) :
    Mark K j r p (slice t) ∧ (slice t).2 < t.2 ∧ (slice t).1.length < t.1.length ∧
      width (slice t) < width t := by
  obtain ⟨b,x,_,v⟩ := dissect a.1 w g
  have o := v.resolve_left (fun f => h (x.trans (congrArg (fun s : Data => s.1.length) f)))
  refine ⟨b,(b.short.1.1.lt a.1).mp ?_,o.word,o.width⟩
  refine (o.left.symm.trans_le (pre_le _ _)).lt_of_ne ?_
  exact fun e => o.word.ne (congrArg List.length e)

theorem index (d : Index K t) (w : Located K j r t p) (g : 0 < r) :
    Short K (body t) ∧ (body t).2 < p.2 ∧ slice t = pack j r p (body t) ∧
      (body t).1.length < t.1.length ∧ width (body t) < width t := by
  obtain ⟨x,a,e⟩ := w.both d
  obtain ⟨v,b,f⟩ := w.right
  obtain ⟨_,_,l,u⟩ := w.sync d
  obtain ⟨o,i,k,_⟩ := dissect d w g
  obtain ⟨q,c,h,z⟩ := o.occ
  have t0 : body t = q := by
    obtain ⟨m,n,_⟩ := w.sync d
    have l0 : headY t.1 = p := (a.head e g).1
    have v0 : Digit.parent t.2 j = r := (b.threshold f g).2
    rw [body,bodyY,bodyB,m,n,l0,v0]
    change (pullY j (slice t).1 p.1,pullB j r (slice t).2) = _
    rw [z,pull_Y o.roof g c h,pull_B o.roof]
  refine ⟨t0.symm ▸ (show Short K q from ⟨c,h.trans (All.double o.roof.good).below⟩),
    by rw [t0];exact h,by rw [t0];exact z,(a.shrink e g).2.2.1,?_⟩
  rw [Nest.Floor.wide,Nest.Floor.wide];exact (b.shrink f g).2.2.2

end R5Series.Figure.Gate.Fall
