import R5SeriesFigureArchBound

/-! 双侧同步比较至 4、6 的整段。紧邻时排除字面界两侧的真实生成。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
open R5Translator (EqualRank)
open Affine (num)
open Fall (Read)
open Wave (Real)
variable {t0 : Data}

theorem compare (b : Mark K j r p s) (a0 : Real K t0) : t0.1 ≤ (peak s).1 ↔ t0.2 ≤ (peak s).2 := by
  by_cases h : Near j r p
  · obtain ⟨q,t,d0,o,e,f⟩ := near_bound b h
    constructor
    · intro l
      have k : t0.2 < t.2 := lt_of_not_ge fun k => (l.trans_lt e).not_ge (a0.lower (o.matched b.roof b.pos) k)
      obtain ⟨n,v0⟩ := d0.cofinal a0 k;exact (v0.trans (d0.stack.inside n)).le
    intro l
    obtain ⟨n,v0⟩ := d0.cofinal a0 (l.trans_lt f)
    exact ((a0.upper (d0.all n).before.matched.1 v0).trans (d0.stack.above n)).le
  have m := (high b h).matched
  rcases a0 with u0|u0
  · exact le u0 m.rank
  exact not_lt.symm.trans (((Index.matched m).lt u0).not.trans not_lt)

theorem bound (b : Mark K j r p s) (l : t0.2 ≤ (peak s).2) : t0.2 < p.2 := by
  obtain ⟨_,d0,e,_⟩ := b.expansion
  have g := d0.matched b.roof b.pos
  obtain ⟨q,m,h,rfl⟩ := d0
  have f : (peak s).2 < (pack j r p q).2 := lt_of_not_ge fun v0 => by
    have r0 := (compare b (.inl g.rank)).mpr v0;rw [e] at r0;exact (before _ b.height).not_ge r0
  exact (l.trans_lt f).trans (occupy b.roof b.pos m h).2
theorem window (b : Mark K j r p s) (e : EqualRank t0.1 t0.2) (l : s.2 < t0.2) (u : t0.2 ≤ (peak s).2) :
    Window K j r t0 p ∧ Rest r (num p.1 (r+2)+1) s t0 := by
  obtain ⟨y,d,f,c⟩ := b.extension
  have m := b.limit.matched.1
  have z := (lt e d).mp (((compare b (.inl e)).mpr u).trans_lt (by
    rw [f,peak_word];exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel b.height) _)))
  have g := between m.rank e d l z f c
  have w := b.occ.window b.roof b.pos
  exact ⟨⟨b.roof,w.low.trans ((lt m.rank e).mpr l).le,
    (lt e b.roof.good.rank).mpr (bound b u),w.long.trans g.word⟩,g⟩

theorem sync (b : Mark K j r p s) (e : EqualRank t0.1 t0.2) (l : s.2 < t0.2) (u : t0.2 ≤ (peak s).2) :
    Window K j r t0 p ∧ Rest r (num p.1 (r+2)+1) s t0 ∧ spanY t0.1 = s.1.length ∧
    spanB t0.2 = width s ∧ slice t0 = s := by
  obtain ⟨w,v⟩ := window b e l u
  obtain ⟨d,f⟩ := b.occ.clear b.roof b.pos
  have z := b.occ.window b.roof b.pos
  obtain ⟨g,h⟩ := v.partial_span d f z.long.le (z.width_gt b.limit.matched.1.rank).le
  obtain ⟨x,y⟩ := w.edges e b.pos
  rw [g] at x;rw [h] at y
  refine ⟨w,v,x,y,?_⟩
  rw [slice,x,y,v.left];refine Prod.ext rfl ?_
  apply All.cols_inj (p:=cut t0 (width s)) (q:=s);rw [cols_cut,v.right]

theorem local_sync (b : Mark K j r p s) (e : Index K t0) (l : s.2 < t0.2) (u : t0.2 ≤ (peak s).2) :
    Zero.Located K j r t0 p ∧ Rest r (num p.1 (r+2)+1) s t0 ∧ spanY t0.1 = s.1.length ∧
    spanB t0.2 = width s ∧ slice t0 = s := by
  obtain ⟨v,z,rfl,d⟩ := e
  have e : Index K (raw v z) := ⟨_,_,rfl,d⟩
  obtain ⟨y,a⟩ := R5WEquality.iso.surjective z
  have m : EqualRank y.val.val z.val.val := ⟨_,_,rfl,rfl,by rw [← a,R5HighIntegrate.rank]⟩
  obtain ⟨wr,w,_,h,o⟩ := sync b (t0:=raw y z) m l u
  have f := Zero.lift_window e wr m
  obtain ⟨x,_,n⟩ := f.both e
  have v0 := b.limit.matched
  have l' := (lt v0.1.rank n).mp ((b.short.1.1.lt e).mpr l)
  have w0 : (raw v z).1 ≤ (peak s).1 := (compare b (.inr e)).mpr u
  obtain ⟨_,w',g,_,i⟩ := sync b (t0:=(v.val.val,x)) n l' ((compare b (.inl n)).mp w0)
  exact ⟨f,⟨w'.left,w.right,w'.word,w'.digit,w.width,w.col⟩,g,h,
    Prod.ext (by have a0 := congrArg Prod.fst i;exact a0) (by have a0 := congrArg Prod.snd o;exact a0)⟩

theorem read (b : Mark K j r p s) (e : EqualRank t0.1 t0.2) (l : s.2 < t0.2) (u : t0.2 ≤ (peak s).2) :
    Read j p s t0 := by
  obtain ⟨w,_,_,_,v⟩ := sync b e l u
  obtain ⟨i,k⟩ := w.indices e
  obtain ⟨x,y⟩ := w.head e b.pos
  refine ⟨i,k,x,y,v,?_,by rw [w.tier,Zero.Window_tier w e,b.roof.good.tier.1];exact ⟨rfl,rfl⟩⟩
  obtain ⟨q,d,h,rfl⟩ := b.occ
  rw [(unpack b.roof b.pos d h).2.2.2.2.1,body,bodyY,bodyB,i,k,x,(w.threshold e b.pos).2]
  change (pullY j (slice t0).1 p.1,pullB j r (slice t0).2) = q
  rw [v,pull_Y b.roof b.pos d h,pull_B b.roof]

theorem read_local (b : Mark K j r p s) (e : Index K t0) (l : s.2 < t0.2) (u : t0.2 ≤ (peak s).2) :
    Read j p s t0 := by
  obtain ⟨v,z,rfl,d⟩ := e
  have e : Index K (raw v z) := ⟨_,_,rfl,d⟩
  obtain ⟨y,a⟩ := R5WEquality.iso.surjective z
  have m : EqualRank y.val.val z.val.val := ⟨_,_,rfl,rfl,by rw [← a,R5HighIntegrate.rank]⟩
  have r0 := read (t0:=raw y z) b m l u
  have n : EqualRank v.val.val (R5WEquality.iso v).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩
  have v0 := b.limit.matched
  have l' := (lt v0.1.rank n).mp ((b.short.1.1.lt e).mpr l)
  have w0 : (raw v z).1 ≤ (peak s).1 := (compare b (.inr e)).mpr u
  have l0 := read (t0:=raw v (R5WEquality.iso v)) b n l' ((compare b (.inl n)).mp w0)
  exact ⟨l0.left,r0.right,l0.first,r0.second,(local_sync b e l u).2.2.2.2,
    Prod.ext (by have c := congrArg Prod.fst l0.body_eq;exact c)
      (by have c := congrArg Prod.snd r0.body_eq;exact c),l0.tier.1,r0.tier.2⟩

theorem known (b : Mark K j r p s) (a : Real K t0) (l : s.2 ≤ t0.2) (h : t0.2 ≤ (peak s).2) :
    Read j p s t0 ∧ spanY t0.1 = s.1.length ∧ spanB t0.2 = width s := by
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

end R5Series.Figure.Gate.Arch
