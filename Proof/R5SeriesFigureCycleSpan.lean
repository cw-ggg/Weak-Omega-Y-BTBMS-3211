import R5SeriesFigureCycleBound

/-! 双列迭代的统一截点。两种分支共用一个字面比较界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Cycle
open R5Translator (EqualRank)
open Affine (num)
open Fall (Mark Read four)
open Wave (Real peak row)
variable {K j r n : ℕ} {p q s t : Data}

theorem ordinary (a : Real K t) : ∃ z : R5WReselectReview.Cut, t.2 = z.val.val := by
  rcases a with ⟨_,_,_,m,_⟩|⟨_,_,rfl,_⟩
  · exact ⟨_,m.symm⟩
  exact ⟨_,rfl⟩

theorem compare (b : Mark K j r p s) (a : Real K t) : t.1 ≤ (crest s).1 ↔ t.2 ≤ (crest s).2 := by
  by_cases h : Tight j r s
  · obtain ⟨y,g⟩ := early b h
    obtain ⟨z,e⟩ := ordinary a
    constructor
    · intro l
      have f : t.2 < (limit j r s).2 := lt_of_not_ge fun k => (l.trans_lt y).not_ge (a.lower (upper b) k)
      obtain ⟨n,v⟩ := cofinal b e f;exact (v.trans (inside b n).2).le
    intro l
    obtain ⟨n,v⟩ := cofinal b e (l.trans_lt g)
    exact ((a.upper (blocks b _).matched.1 v).trans (inside b n).1).le
  have m := (delayed b h).upper
  rcases a with u|u
  · exact le u m.rank
  exact not_lt.symm.trans (((Index.matched m).lt u).not.trans not_lt)

theorem bound (b : Mark K j r p s) (u : t.2 ≤ (crest s).2) : t.2 ≤ (limit j r s).2 := by
  unfold limit;split
  · have e := (early b ‹_›).2;rw [limit,if_pos ‹_›] at e;exact (u.trans_lt e).le
  exact u

theorem window (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (crest s).2) :
    Window K j r t p ∧ Rest r (num p.1 (r+2)+1) s t := by
  obtain ⟨y,d,f,c⟩ := b.extension
  have m := b.limit.matched.1
  have z := (lt e d).mp (((compare b (.inl e)).mpr u).trans_lt (by
    rw [f,crest_word];exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel b.height) _)))
  have g := between m.rank e d l z f c
  have w := b.occ.window b.roof b.pos
  exact ⟨⟨b.roof,w.low.trans ((lt m.rank e).mpr l).le,
    (lt e b.roof.good.rank).mpr ((bound b u).trans_lt (low b)),w.long.trans g.word⟩,g⟩

theorem sync (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (crest s).2) :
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

theorem local_sync (b : Mark K j r p s) (e : Index K t) (l : s.2 < t.2) (u : t.2 ≤ (crest s).2) :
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
  have w0 : (raw v z).1 ≤ (crest s).1 := (compare b (.inr e)).mpr u
  obtain ⟨_,w',g,_,i⟩ := sync b (t:=(v.val.val,x)) n l' ((compare b (.inl n)).mp w0)
  exact ⟨f,⟨w'.left,w.right,w'.word,w'.digit,w.width,w.col⟩,g,h,
    Prod.ext (by have a0 := congrArg Prod.fst i;exact a0) (by have a0 := congrArg Prod.snd o;exact a0)⟩

theorem read (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (crest s).2) :
    Read j p s t := by
  obtain ⟨w,_,_,_,v⟩ := sync b e l u
  obtain ⟨i,k⟩ := w.indices e
  obtain ⟨x,y⟩ := w.head e b.pos
  refine ⟨i,k,x,y,v,?_,by rw [w.tier,Zero.Window_tier w e,b.roof.good.tier.1];exact ⟨rfl,rfl⟩⟩
  obtain ⟨q,d,h,rfl⟩ := b.occ
  rw [(unpack b.roof b.pos d h).2.2.2.2.1,body,bodyY,bodyB,i,k,x,(w.threshold e b.pos).2]
  change (pullY j (slice t).1 p.1,pullB j r (slice t).2) = q
  rw [v,pull_Y b.roof b.pos d h,pull_B b.roof]

theorem read_local (b : Mark K j r p s) (e : Index K t) (l : s.2 < t.2) (u : t.2 ≤ (crest s).2) :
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
  have w0 : (raw v z).1 ≤ (crest s).1 := (compare b (.inr e)).mpr u
  have l0 := read (t:=raw v (R5WEquality.iso v)) b n l' ((compare b (.inl n)).mp w0)
  exact ⟨l0.left,r0.right,l0.first,r0.second,(local_sync b e l u).2.2.2.2,
    Prod.ext (by have c := congrArg Prod.fst l0.body_eq;exact c)
      (by have c := congrArg Prod.snd r0.body_eq;exact c),l0.tier.1,r0.tier.2⟩

theorem known (b : Mark K j r p s) (a : Real K t) (l : s.2 ≤ t.2) (h : t.2 ≤ (crest s).2) :
    Read j p s t ∧ spanY t.1 = s.1.length ∧ spanB t.2 = width s := by
  rcases l.eq_or_lt with l|l
  · obtain rfl := a.eq b.limit.matched.1 l
    have w := b.occ.window b.roof b.pos
    have e := b.limit.matched.1.rank
    obtain ⟨x,y⟩ := b.occ.whole b.roof b.pos
    obtain ⟨i,k⟩ := w.indices e
    obtain ⟨u,v⟩ := w.head e b.pos
    refine ⟨⟨i,k,u,v,?_,rfl,by rw [b.roof.good.tier.1];exact ⟨w.tier,Zero.Window_tier w e⟩⟩,x,y⟩
    rw [slice,x,y,List.take_length];exact Prod.ext rfl (All.full _ le_rfl)
  rcases a with e|e
  · obtain ⟨_,_,x,y,_⟩ := sync b e l h
    exact ⟨read b e l h,x,y⟩
  obtain ⟨_,_,x,y,_⟩ := local_sync b e l h
  exact ⟨read_local b e l h,x,y⟩

end R5Series.Figure.Gate.Cycle
