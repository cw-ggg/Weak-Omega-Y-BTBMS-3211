import R5SeriesFigureFallDirect

/-! 任意公开位若与后一列有底行边，则该边在普通侧就是后一列的第一头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Wave
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Trace Stamp dbl)
open Layer (Points)
open R5TriProbe (R)
noncomputable section
variable {K j r a i u v : ℕ} {A B : Table} {x : Cut} {cs : List TBMS.Native.Column} {P : Points}

theorem unique (t : Trace A cs P) (b : P a u) (c : P a v) : u = v := by
  induction t with
  | base => exact b.2.trans c.2.symm
  | mark _ _ t _ _ _ ih =>
    rcases b with b|⟨rfl,rfl⟩ <;> rcases c with c|⟨e,d⟩
    · exact ih b c
    · have := (t.info b).1;rw [take_n] at this;omega
    · have := (t.info c).1;rw [take_n] at this;omega
    exact d.symm
  | part _ _ _ _ _ ih => exact ih b c

def Link (cs : List TBMS.Native.Column) (u : ℕ) :=
  ∃ c, cs[u+1]? = some c ∧ (c = R5PointAnchor.bare (u+1) ∨ ∃ v, c = dbl u v)

theorem Link.more {d : List TBMS.Native.Column} (t : Link cs u) : Link (cs ++ d) u := by
  obtain ⟨c,h,f⟩ := t
  exact ⟨_,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1];exact h,f⟩

theorem last (t : Trace A cs P) (b : P a u) (l : 2 < a) (k : A.n = a+1) : cs.length = u+1 := by
  induction t with
  | base => exact (l.ne' b.1).elim
  | mark _ _ t _ _ _ _ =>
    rcases b with b|⟨rfl,rfl⟩
    · have := (t.info b).1;rw [take_n] at this;omega
    rw [List.length_append];rfl
  | @part A cs P e r v z w t _ _ eq ih =>
    have m := (t.info b).1;rw [take_n] at m
    have h : code z = .nil := by
      by_contra f
      have p := R5PointAnchor.smaller f 0
      rw [← eq,wt_empty (by omega)] at p
      exact p.not_ge bot_le
    rw [Socket.run,h,TBMS.Native.Expr.columns,List.map_nil,List.append_nil];exact ih b (by rw [take_n];omega)

theorem link (t : Trace A cs P) (b : P a u) (l : 2 < a) (k : A G a (a+1)) : Link cs u := by
  induction t with
  | base => exact (l.ne' b.1).elim
  | @mark A cs P e r v m z w _ t f site _ ih =>
    have n := bound k
    rcases b with b|⟨rfl,rfl⟩
    · rcases lt_or_ge (a+1) e with h|h
      · exact (ih b (take_bit.mpr ⟨h,k⟩)).more
      have s : e = a+1 := by omega
      have d := Table.lt f.low
      rw [s] at f d
      have o := f.order
      have y : r = a := by rcases f.limit k with ⟨_,y⟩|⟨_,y⟩ <;> omega
      subst r
      obtain rfl := unique t b site
      have q := last t b l (by rw [take_n];omega)
      exact ⟨_,by rw [← q,List.getElem?_concat_length],.inr ⟨_,rfl⟩⟩
    omega
  | @part A cs P e r v z w t f site eq ih =>
    have n := bound k
    have m := (t.info b).1;rw [take_n] at m
    rcases lt_or_ge (a+1) e with h|h
    · exact (ih b (take_bit.mpr ⟨h,k⟩)).more
    have o := (f.limit (by omega) h k).2
    have d := f.early
    obtain rfl : r = a := by omega
    obtain rfl := unique t b site
    have q := last t b l (by rw [take_n];omega)
    obtain ⟨s,c⟩ := R5Global.Ordinary.front ((wt_pos (by omega : e < A.n)).trans_eq eq)
    refine ⟨_,?_,.inl rfl⟩
    rw [Socket.run,c,← q,List.getElem?_append_right le_rfl,Nat.sub_self,List.map_cons,
      List.getElem?_cons_zero,Socket.port_nil,q]

end
end R5Series.Figure.Gate.Wave
