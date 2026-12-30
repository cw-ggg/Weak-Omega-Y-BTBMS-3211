import R5SeriesFigureArchZeta

/-! 双侧统一字面界取 4、6。紧邻情形只用于比较，实际母项是原指标后继像。 -/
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
open R5PointAnchor (bare)
open Wave (Real)

theorem peak_word (s : Data) : (peak s).1 = s.1 ++ [4,6] := rfl

theorem crest_lt (s : Data) : (Cycle.crest s).1 < (peak s).1 ∧ (Cycle.crest s).2 < (peak s).2 := by
  rw [Cycle.crest_word,peak_word,← All.prior_iff,Cycle.crest_cols,peak_cols,Fall.four_cols,List.append_assoc]
  exact ⟨(List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.cons (.rel (by decide : 5 < 6))) _),
    All.prior.prepend (by simp [All.prior,TBMS.Native.lexRun,TBMS.Native.columnCmp,Grid.dbl,
      R5PointAnchor.bare,TBMS.Native.column_comparators,TBMS.Native.Column.entries,TBMS.Native.entryCmp];rfl) _⟩

theorem Holds.columns (d0 : Holds K s q) :
    Figure.cols (roof s q) = Figure.cols (four s) ++ (Figure.cols q).map (Socket.port (width s) (width s+1)) := by
  obtain ⟨_,_,_,x0,_,_,_,t0,rfl,rfl,f⟩ := d0
  rw [f.eq,f.step.eq];change (code t0).columns = (code x0).columns ++ _
  rw [f.out,Socket.out_cols,Socket.run,f.position];rfl

theorem Holds.start (d0 : Holds K s q) : ∃ cs, cols (roof s q) = cols (four s) ++ R5PointAnchor.bare (width s+1)::cs := by
  obtain ⟨_,b,rfl,b0⟩ := Zero.real d0.cap
  obtain ⟨_,e⟩ := R5Global.Ordinary.front b0.1.info.1
  rw [d0.columns];change ∃ cs, _ ++ (code b).columns.map _ = _
  rw [e,List.map_cons,Socket.port_nil];exact ⟨_,rfl⟩

theorem prefix_ord {t0 : Data} (d0 : Holds K s q) (l : cols (roof s q) <+: cols t0) : t0.2 < (peak s).2 := by
  obtain ⟨u0,h⟩ := d0.start
  obtain ⟨_,e⟩ := l
  rw [← All.prior_iff,← e,h,List.append_assoc,peak_cols]
  apply All.prior.prepend
  simp [All.prior,TBMS.Native.lexRun,TBMS.Native.columnCmp,Grid.dbl,R5PointAnchor.bare,
    TBMS.Native.column_comparators,TBMS.Native.Column.entries,TBMS.Native.entryCmp];rfl

theorem Stack.pre (d0 : Stack K s q) (n : ℕ) : cols s <+: cols (iterate s q n) := by
  induction n with
  | zero => exact List.prefix_rfl
  | succ n ih =>
    rw [iterate_succ,(d0 n).columns,Fall.four_cols,List.append_assoc]
    exact ih.trans (List.prefix_append _ _)

theorem Stack.inside (d0 : Stack K s q) (n : ℕ) : (iterate s q n).2 < (peak s).2 := by
  have k : (iterate s q n).2 < (iterate s q (n+1)).2 := d0.order (Nat.lt_succ_self _)
  apply k.trans;rw [← shift];exact prefix_ord d0.head (d0.tail.pre _)

theorem near_bound (b : Mark K j r p s) (h : Near j r p) : ∃ q t,
    Loop K s q t ∧ Occupied K j r p t ∧ (peak s).1 < t.1 ∧ (peak s).2 < t.2 := by
  obtain ⟨a,g,q,f,l,rfl⟩ := b
  have d0 : Short K q := ⟨f,l.trans (All.double a.good).below⟩
  have o : Occupied K j r p (pack j r p (bump q)) := ⟨_,d0.bump.1,under_bump a g f l,rfl⟩
  have m := Fall.marked a g d0 l
  have c : (pack j r p (bump q)).1 = (pack j r p q).1 ++ [Affine.num p.1 (r+2)+1] := by
    have z := (Zero.lower d0).1
    simp only [pack,bump,Affine.step,List.drop_append_of_le_length z.le,List.map_append,List.map_singleton,
      List.append_assoc,a.digits,show 2+(Affine.num p.1 (r+2)+2)-3=Affine.num p.1 (r+2)+1 by omega]
  have e : cols (pack j r p (bump q)) = cols (pack j r p q) ++ [R5PointAnchor.bare (r+1)] := by
    obtain ⟨y,x,rfl,k⟩ := anchor a g
    obtain ⟨u0,b0,rfl,d1⟩ := Zero.real d0
    obtain ⟨_,_,t0,_⟩ := Zero.real d1.bump
    rw [t0,cols,cols,pack,pack,raw,raw,raw,place_code k,place_code k,
      last_blank (Zero.bump_rank t0),Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]
  refine ⟨_,_,immediate a g d0 l h,o,by rw [c];exact before _ m.height,?_⟩
  rw [← All.prior_iff,peak_cols,Fall.four_cols,List.append_assoc,e]
  apply All.prior.prepend
  rw [List.cons_append,List.nil_append,All.prior,List.map_cons,TBMS.Native.lexRun,All.below_bare g]

end R5Series.Figure.Gate.Arch
