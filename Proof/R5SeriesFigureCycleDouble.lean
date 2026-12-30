import R5SeriesFigureCycleDoor

/-! 首块的第二列为双头时，降去第二父号并取展开，局部秩恰为新双零父号列所在前缀的秩。 -/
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
open Fall (Over Single Step Double)
open Wave (peak)
noncomputable section
variable {K a u : ℕ} {A B : Table} {v y w : GeneratedExpr} {z x t b d : Cut}
  {cs : List TBMS.Native.Column} {P : Points}

theorem once (f : (code t).columns = (code x).columns ++ [dbl u 0])
    (r : R5PointAnchor.Ready (code x).columns) :
    code (child t 1) = Socket.out (code x).columns u (code x) := by
  have m : code t = (code x).snoc ((R5PointAnchor.bare (u+1)).snoc 1 .nil) :=
    TBMSY.BTBMS.NER.Raw.Scope.cols_inj f
  obtain ⟨zs,e,_⟩ := r.2
  have q := R5PointAnchor.cut_root e (R5PointAnchor.bare (u+1)) 1
  rw [← m] at q
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [R5PointAnchor.next_code q,TBMSY.Band.list_columns,R5PointAnchor.recursion e,
    Socket.out_cols,Socket.run,Socket.full r,R5PointAnchor.blocks,List.append_nil]

theorem at_double (f : Step K v z y x) (q : ∃ P, Trace (board v) (code z).columns P ∧ P 2 0)
    (d : Double K (board y) (code x).columns (board v).n 2 (code z).columns.length 0) :
    Loop K (peak (raw v z)) := by
  obtain ⟨A,t,o,s,c⟩ := d
  have h := s.basic
  have n := f.over.size
  have i := o.slice.cross (by decide : 0 < 1)
  have l : 2 < (board v).n := by
    have b := congrArg Table.n f.base.front;rw [take_n,begin_n (by omega)] at b;omega
  have b : Linked A 2 (board y).n := fun {_} e a => (o.same a).mp (f.level.linked e a)
  have g : R5PointAnchor.Live (code x) := ⟨_,_,_,_,f.col⟩
  have p : 0 < R (child x 1) := zero_le.trans_lt (R5PointAnchor.increasing g (by decide : 0 < 1))
  refine door f q (Shift.term_slice o.slice o.size h.mark le_rfl 1) (h.next l i b 0)
    (by rw [term_cut _ _ le_rfl,o.front]) ?_ (once c f.level.fixed.ready) ?_
  · rw [shift_rank h.mark 0 i (fun z t => ⟨(h.bound z t).1,by decide⟩),term_zero,o.front,f.level.fixed.eq]
  rw [← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one]
  exact (Order.succ_le_iff.mpr p).trans_lt (R5PointAnchor.smaller g.ne _)

end
end R5Series.Figure.Gate.Cycle
