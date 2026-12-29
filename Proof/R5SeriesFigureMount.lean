import R5SeriesFigureHost

/-! 普通侧单出口代换。接入任意较小的标准式，接入结果仍为生成式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Stamp dbl Trace)
open TBMS.Native (Column)
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open BTBMS (Forest)
variable {K j n : ℕ} {y u v : GeneratedExpr} {x z : Cut} {p : Data}

def mountB (j : ℕ) (p t : Forest) : Forest :=
  .node (p.cols.take j ++ [(j-1,.empty)] :: (BTBMS.Scan.shift 0 j t).cols.tail)

noncomputable section

theorem mount_code (b : Host K j y x) (r : R5PointAnchor.Ready (code z).columns) :
    R4Validity.enc (mountB j x.val.val z.val.val) = Socket.out ((code x).columns.take j) (j-1) (code z) := by
  apply Scope.cols_inj
  have f : (R4Validity.enc (BTBMS.Scan.shift 0 j z.val.val)).columns =
      (code z).columns.map (raiseColumn 1 j) := by
    rw [← R4Validity.raise_enc,raised_columns];rfl
  rw [Socket.out_cols,Socket.run,Socket.full r,b.count,mountB,R4Validity.columns,BTBMS.Tree.cols,
    List.map_append,List.map_cons,List.map_take,List.map_tail,← R4Validity.columns,← R4Validity.columns,f,
    ← List.map_tail]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

theorem Host.next_code (b : Host K j y x) (n : ℕ) :
    code (child x (n+1)) = Socket.out ((code x).columns.take j) (j-1) (code (child x n)) := by
  obtain ⟨_,t,_⟩ := b.site
  obtain ⟨_,zs,yc,_⟩ := t.safe
  let cs := (code x).columns.take j
  let X := TBMS.Native.Expr.ofColumns cs
  have xf : X.columns = cs := TBMSY.Band.list_columns _
  have xh : X.columns = .nil :: zs := xf.trans yc
  let d := R5PointAnchor.bare (j-1+1)
  have kids (i : ℕ) : (code (child x i)).columns = X.columns ++
      R5PointAnchor.blocks zs d X.columns.length 0 i := by
    have f := R5PointAnchor.cut_root xh d i
    have y0 : code x = X.snoc (d.snoc 1 .nil) := by
      apply Scope.cols_inj;rw [b.col,TBMS.Native.Expr.columns,xf];rfl
    rw [← y0] at f
    rw [R5PointAnchor.next_code f,TBMSY.Band.list_columns]
  apply Scope.cols_inj
  rw [kids,R5PointAnchor.recursion xh,← kids,xf,Socket.out_cols,Socket.run,Socket.full (b.fixed n).ready]

theorem Host.place (b : Host K j y x) (l : Level K (board v) z) (h : R z < R x) :
    ∃ u, ∃ t : Cut, Bridge K (j+2) (j+1) b.mark.peak.down (board v) (board u) ∧
      code t = Socket.out ((code x).columns.take j) (j-1) (code z) ∧ R t < R x := by
  obtain ⟨n,a⟩ := R5PointAnchor.cofinal h
  obtain ⟨u,c⟩ := (b.bridge n).send l (a.trans_eq (b.fixed n).eq.symm)
  have w := b.wide
  obtain ⟨t,d,f⟩ := Rows.shrink (by rw [b.count];omega) (b.next_code n) a
  have ne : code x ≠ .nil := by
    intro g;have s := b.len;rw [g,TBMS.Native.Expr.columns] at s;contradiction
  exact ⟨u,t,c,f,d.trans_lt (R5PointAnchor.smaller ne _)⟩

theorem Host.result {t : Cut} (b : Host K j y x) (l : Level K (board v) z)
    (c : Bridge K (j+2) (j+1) b.mark.peak.down (board v) (board u))
    (f : code t = Socket.out ((code x).columns.take j) (j-1) (code z)) : Level K (board u) t := by
  have a := l.wide
  have h := b.wide
  have d := c.len
  have e : (board u).take (j+2) = (board y).take (j+2) := by
    rw [← take_take _ (Nat.le_succ (j+2)),c.front (by omega)]
    exact take_eq (b.mark.peak.down_same.trans (take_same _ _).symm)
      (by rw [Peak.down_n];omega) (by rw [take_n,b.size];omega)
  obtain ⟨P,m,g⟩ := b.site
  have a0 := Grid.Trace.part (A:=board u) (by omega : j+2 ≤ (board u).n)
    (by rw [e];exact m) c.exit g (c.rank.symm.trans l.fixed.eq)
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ j+2),e,take_take _ (by omega),b.shape.beginY],
    a0.chain,c.attached',Grid.solve _ a0 (by rw [f,Socket.out_cols])⟩

end
end R5Series.Figure.Nest
