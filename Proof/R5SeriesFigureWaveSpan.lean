import R5SeriesFigureWaveRank

/-! 到迭代上确界为止，原单出口的内部指标和两侧真实截点均保持不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Wave
open R5Translator (EqualRank)
open Affine (num)
open Fall (Mark Read four)
variable {K j r n : ℕ} {p q s t : Data}

theorem window (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (peak s).2) :
    Window K j r t p ∧ Rest r (num p.1 (r+2)+1) s t := by
  obtain ⟨y,d,f,c⟩ := b.extension
  have m := b.limit.matched.1
  have n := matched b
  have z : (peak s).2 < y.2 := (lt n.rank d).mp (by
    rw [f,peak];exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel b.height) _))
  have g := between m.rank e d l (u.trans_lt z) f c
  have w := b.occ.window b.roof b.pos
  exact ⟨⟨b.roof,w.low.trans ((lt m.rank e).mpr l).le,
    (lt e b.roof.good.rank).mpr (u.trans_lt (low b)),w.long.trans g.word⟩,g⟩

theorem sync (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (peak s).2) :
    Window K j r t p ∧ Rest r (num p.1 (r+2)+1) s t ∧ spanY t.1 = s.1.length ∧
    spanB t.2 = width s ∧ slice t = s := by
  obtain ⟨w,v⟩ := window b e l u
  obtain ⟨d,f⟩ := b.occ.clear b.roof b.pos
  have z := b.occ.window b.roof b.pos
  obtain ⟨g,h⟩ := v.partial_span d f z.long.le (z.width_gt b.limit.matched.1.rank).le
  obtain ⟨x,y⟩ := w.edges e b.pos
  rw [g] at x;rw [h] at y
  refine ⟨w,v,x,y,?_⟩
  rw [slice,x,y,v.left];refine Prod.ext rfl ?_
  apply All.cols_inj (p:=cut t (width s)) (q:=s);rw [cols_cut,v.right]

theorem local_sync (b : Mark K j r p s) (e : Index K t) (l : s.2 < t.2) (u : t.2 ≤ (peak s).2) :
    Zero.Located K j r t p ∧ Rest r (num p.1 (r+2)+1) s t ∧ spanY t.1 = s.1.length ∧
    spanB t.2 = width s ∧ slice t = s := by
  obtain ⟨v,z,rfl,d⟩ := e
  have e : Index K (raw v z) := ⟨_,_,rfl,d⟩
  obtain ⟨y,a⟩ := R5WEquality.iso.surjective z
  have m : EqualRank y.val.val z.val.val := ⟨_,_,rfl,rfl,by rw [← a,R5HighIntegrate.rank]⟩
  obtain ⟨wr,w,_,h,o⟩ := sync b (t:=raw y z) m l u
  have f := Zero.lift_window e wr m
  obtain ⟨x,_,n⟩ := f.both e
  have v0 := b.limit.matched
  have l' := (lt v0.1.rank n).mp ((b.short.1.1.lt e).mpr l)
  have u' := le_of_not_gt fun d => u.not_gt (((short b).1.lt e).mp ((lt (matched b).rank n).mpr d))
  obtain ⟨_,w',g,_,i⟩ := sync b (t:=(v.val.val,x)) n l' u'
  exact ⟨f,⟨w'.left,w.right,w'.word,w'.digit,w.width,w.col⟩,g,h,
    Prod.ext (by have a0 := congrArg Prod.fst i;exact a0) (by have a0 := congrArg Prod.snd o;exact a0)⟩

theorem read (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (peak s).2) :
    Read j p s t := by
  obtain ⟨w,_,_,_,v⟩ := sync b e l u
  obtain ⟨i,k⟩ := w.indices e
  obtain ⟨x,y⟩ := w.head e b.pos
  refine ⟨i,k,x,y,v,?_,by rw [w.tier,Zero.Window_tier w e,b.roof.good.tier.1];exact ⟨rfl,rfl⟩⟩
  obtain ⟨q,d,h,rfl⟩ := b.occ
  rw [(unpack b.roof b.pos d h).2.2.2.2.1,body,bodyY,bodyB,i,k,x,(w.threshold e b.pos).2]
  change (pullY j (slice t).1 p.1,pullB j r (slice t).2) = q
  rw [v,pull_Y b.roof b.pos d h,pull_B b.roof]

theorem read_local (b : Mark K j r p s) (e : Index K t) (l : s.2 < t.2) (u : t.2 ≤ (peak s).2) :
    Read j p s t := by
  obtain ⟨v,z,rfl,d⟩ := e
  have e : Index K (raw v z) := ⟨_,_,rfl,d⟩
  obtain ⟨y,a⟩ := R5WEquality.iso.surjective z
  have m : EqualRank y.val.val z.val.val := ⟨_,_,rfl,rfl,by rw [← a,R5HighIntegrate.rank]⟩
  have r0 := read (t:=raw y z) b m l u
  have n : EqualRank v.val.val (R5WEquality.iso v).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩
  have v0 := b.limit.matched
  have l' := (lt v0.1.rank n).mp ((b.short.1.1.lt e).mpr l)
  have u' := le_of_not_gt fun d => u.not_gt (((short b).1.lt e).mp ((lt (matched b).rank n).mpr d))
  have l0 := read (t:=raw v (R5WEquality.iso v)) b n l' u'
  exact ⟨l0.left,r0.right,l0.first,r0.second,(local_sync b e l u).2.2.2.2,
    Prod.ext (by have c := congrArg Prod.fst l0.body_eq;exact c)
      (by have c := congrArg Prod.snd r0.body_eq;exact c),l0.tier.1,r0.tier.2⟩

theorem read_peak (b : Mark K j r p s) : Read j p s (peak s) :=
  read b (matched b).rank (bottom_peak b) le_rfl

theorem not_old (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : (four s).2 < t.2) (u : t.2 ≤ (peak s).2) :
    Refused R5Translator.falls t := by
  obtain ⟨w,_,_,_,v⟩ := sync b e ((Fall.four_lt b).trans l) u
  apply refused _ e
  intro d
  have a := (Fall.success_iff _).mpr ((Fall.graph _ _).mp d)
  have k := ((Fall.positive_exact w e b.pos).mp a).2
  rw [v] at k
  rcases k with q|q|⟨z,m,q⟩
  · exact ((Fall.four_lt b).trans l).ne (congrArg Prod.snd q.symm)
  · exact l.ne (congrArg Prod.snd q.symm)
  exact l.not_ge ((congrArg Prod.snd q).trans_le (Fall.point b.limit b.short.2.2 z.short.1 m).2.2.2.le)

end R5Series.Figure.Gate.Wave
