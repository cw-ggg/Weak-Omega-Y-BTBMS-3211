import R5SeriesFigureCycleTwo

/-! 复制首位是双零父号列。若后面容得下局部秩二，便有一组两列的迭代母项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Stamp dbl)
open Layer (After Points)
open Fall (Over Single Step)
open Wave (peak)
noncomputable section
variable {K a u : ℕ} {A B : Table} {v y w : GeneratedExpr} {z x t b d : Cut}
  {cs : List TBMS.Native.Column} {P : Points}

theorem trace_single (s : Over K A B) (p : A.Peak B.n G a) (l : 2 < a)
    (q : Trace B cs P) (k : P a u) : Trace A (cs ++ [R5PointAnchor.bare (u+1)]) P := by
  have m := s.size
  have g : After A B.n a := by
    refine ⟨l,p.left,fun {i} z h => ?_,?_⟩
    · obtain rfl : i = B.n := by omega
      exact p.bit
    intro h i j _ z e
    have := bound e
    obtain rfl : j = B.n := by omega
    have r := ((p.high e).1).antisymm (minG e)
    exact ⟨r,(p.high e).2 r⟩
  obtain ⟨c,r,f,_⟩ := Nest.Floor.one_exists K
  have e : wt B.n A = R c := by
    rw [wt_blank m le_rfl (fun h b => h.not_gt (Table.lt b)),wt_empty (by rw [take_n];omega),
      Order.succ_eq_add_one,zero_add,f]
  have a0 := Trace.part (A:=A) (by omega : B.n ≤ A.n) (by rw [s.front];exact q) g k e
  rw [r,Socket.run,TBMS.Native.one,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,List.nil_append,
    List.map_cons,List.map_nil,Socket.port_nil] at a0;exact a0

theorem from_end (f : Wave.End K v z y x w t)
    (g : Single K (board w) (code t).columns (board v).n (code z).columns.length) : Loop K (peak (raw v z)) := by
  obtain ⟨A,b,o,m,e⟩ := g
  obtain ⟨u,rfl⟩ := o.slice.real
  have k := f.long
  obtain ⟨P,t0,i⟩ := f.trace_x
  have a0 := f.base.fixed.ready.1
  have d : 2 < (board v).n := by omega
  refine ⟨_,_,_,_,_,_,f.value,f.level_last,⟨P,by rw [f.lastCol];exact trace_single f.overLast f.lastPeak d t0 i,i⟩,
    ⟨d,by omega,f.size,?_,f.mark.same (f.overLast.same f.lastPeak.left),f.peak',?_,?_⟩,o,m,e⟩
  · rw [f.lastCol,f.col,TBMS.Native.Expr.columns,List.length_append,List.length_append];rfl
  · rw [f.lastCol,f.col,TBMS.Native.Expr.columns,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [f.lastCol,show (code z).columns.length+1=(code x).columns.length by
    rw [f.col,TBMS.Native.Expr.columns,List.length_append];rfl,List.getElem?_concat_length]

theorem door (f : Step K v z y x) (q : ∃ P, Trace (board v) (code z).columns P ∧ P 2 0)
    (s : Slice K A) (m : After A (board y).n (board v).n) (w : A.take (board y).n = board y)
    (e : wt (board y).n A = R b) (r : code d = Socket.out (code x).columns (code z).columns.length (code b))
    (h : 1 < R b) : Loop K (peak (raw v z)) := by
  obtain ⟨C,o,p,D,g,k⟩ := two m s w (h.trans_eq e.symm)
  obtain ⟨u,rfl⟩ := o.slice.real
  obtain ⟨a,l,n,c⟩ := ordinary_two (by rw [f.col,TBMS.Native.Expr.columns,List.length_append];exact Nat.lt_succ_self _) r h
  have v0 : Wave.End K v z y x u a := ⟨⟨f,q,_,_,o,p,n⟩,o,p,n⟩
  exact from_end v0 ⟨D,l,g,k,c⟩

end
end R5Series.Figure.Gate.Cycle
