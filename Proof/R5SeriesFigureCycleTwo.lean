import R5SeriesFigureCycleUpper

/-! 单出口的局部秩超过一时，可降至恰好两个连续单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Exponents (Shift)
open R5Global.Level (Slice)
open Layer (After)
open Fall (Over Single)
noncomputable section
variable {K j n e a u : ℕ} {A B : Table} {z x t : Cut} {cs : List TBMS.Native.Column}

theorem down (v : After A e a) (s : Slice K A) (size : e ≤ A.n) {o : Ordinal.{0}} (t : o ≤ wt e A) :
    ∃ B, Slice K B ∧ After B e a ∧ e ≤ B.n ∧ B.take e = A.take e ∧ wt e B = o := by
  induction A using (wf e).induction with
  | h A ih =>
    rcases t.eq_or_lt with b|l
    · exact ⟨_,s,v,size,rfl,b.symm⟩
    obtain ⟨C,k,m⟩ : ∃ C, Edge e C A ∧ o ≤ wt e C := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have d := v.root.trans v.early
    have f : Slice K C ∧ After C e a ∧ e ≤ C.n ∧ C.take e = A.take e := by
      cases k with
      | take w u => exact ⟨Shift.cut s (by omega),v.take _,le_min u size,take_take _ u⟩
      | copy w p u b q =>
        rw [term_eq p b q]
        have h := u.trans p.left.le
        exact ⟨Shift.term_slice s w p (by omega) _,v.next p u _,by rw [term_n];exact h.trans (border_ge _ _ _),
          term_cut _ _ h⟩
    obtain ⟨B,b,c,o',q,h⟩ := ih C k f.2.1 f.1 f.2.2.1 m
    exact ⟨B,b,c,o',q.trans f.2.2.2,h⟩

theorem one (v : After A B.n a) (s : Slice K A) (f : A.take B.n = B) (h : wt B.n A = 1) :
    Over K A B ∧ A.Peak B.n G a := by
  rw [← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one] at h
  obtain ⟨i,l,n,r,p⟩ := v.succ h
  have b : i = B.n := l.antisymm' (le_of_not_gt fun u => (wt_pos (d:=B.n) (A:=A.take i)
    (by rw [take_n];omega)).ne' r)
  subst i;exact ⟨⟨s,n,f⟩,p⟩

theorem two (v : After A B.n a) (s : Slice K A) (f : A.take B.n = B) (h : 1 < wt B.n A) :
    ∃ C, Over K C B ∧ C.Peak B.n G a ∧ ∃ D, Over K D C ∧ D.Peak C.n G a := by
  have w : B.n ≤ A.n := by have k := congrArg Table.n f;rw [take_n] at k;omega
  obtain ⟨D,d,g,_,l,o⟩ := down v s w (Order.succ_le_iff.mpr h)
  obtain ⟨i,m,n,b,p⟩ := g.succ o
  have r := g.root.trans g.early
  obtain ⟨c,t⟩ := one (g.take i) (Shift.cut d (by omega)) (by rw [take_take _ m,l,f]) b
  have j : (D.take i).n = i := by rw [take_n];omega
  exact ⟨_,c,t,D,⟨d,by rw [j,n],by rw [j]⟩,by rw [j];exact p⟩

theorem ordinary_one (h : R z = 1) : code z = TBMS.Native.one := by
  obtain ⟨q,d,r,_⟩ := Nest.Floor.one_exists 0
  rw [Anchor.eq_rank (h.trans r.symm),d]

theorem ordinary_two (v : u < cs.length) (f : code x = Socket.out cs u (code z)) (h : 1 < R z) :
    ∃ t d : Cut, (code t).columns = cs ++ [R5PointAnchor.bare (u+1)] ∧
      (code d).columns = (code t).columns ++ [R5PointAnchor.bare (u+1)] := by
  obtain ⟨q,r⟩ := lowerAt h
  obtain ⟨t,_,l⟩ := Rows.shrink v f (r.trans_le h.le)
  have h' := Order.succ_le_iff.mpr (r.trans_lt h)
  obtain ⟨b,g⟩ : ∃ b : Cut, R b = Order.succ (R q) := by
    rcases h'.eq_or_lt with m|m
    · exact ⟨_,m.symm⟩
    exact lowerAt m
  obtain ⟨d,_,n⟩ := Rows.shrink v f (g.trans_le h')
  refine ⟨t,d,?_,?_⟩
  · rw [l,ordinary_one r,Socket.out_cols,Socket.run,TBMS.Native.one,TBMS.Native.Expr.columns,
      TBMS.Native.Expr.columns,List.nil_append,List.map_cons,List.map_nil,Socket.port_nil]
  rw [n,last_blank g,l,Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]

end
end R5Series.Figure.Gate.Cycle
