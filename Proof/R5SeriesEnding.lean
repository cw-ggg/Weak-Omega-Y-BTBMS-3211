import R5SeriesRepetition

/-! 双头末点在第 2 列切割，上一子项恰为闭段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Layer
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A : Table} {e r x n a i j k d v u : ℕ} {P : Points} {cs b : List TBMS.Native.Column} {y : Cut}

theorem EndPoint.next (q : EndPoint A e r) (z : 2 < r) (c : Cross A 2 1)
    (s : Linked A 2 e) (n : ℕ) : After (term q.mark (n+1)) e r := by
  have w := lt q.site
  have t (m : ℕ) : Linked (term q.mark m) 2 (term q.mark m).n := by
    apply links _ (by decide) _ s
    exact ((q.mark.right_iff le_rfl).mpr ⟨Table.trans (s z w) ((q.mark.right_iff q.lower).mp q.site).1,
      Addr.tip_left _ (by decide : 0 < 2) _ _⟩)
  have l := q.mark.left
  have f : term q.mark (n+1) G r e := take_bit.mpr
    ⟨by rw [border,Nat.succ_mul];omega,((tiles _ _).start (Nat.lt_succ_self _)).mpr q.site⟩
  refine ⟨z,w,?_,?_⟩
  · intro j k b
    rcases k.eq_or_lt with rfl|m
    · exact f
    have u : j-(e-2) < (term q.mark n).n := by
      rw [term_n,border,Nat.succ_mul] at b;rw [term_n,border];omega
    have h := (periodic q.mark n).carry u (t n (by omega) u)
    rw [push_right (show 2 ≤ j-(e-2) by omega),Nat.sub_add_cancel (by omega),push_at,
      Nat.add_sub_of_le l.le,map_left (valid f) (show G.size ≤ 2 by decide)] at h
    exact Table.trans f h
  intro g i j y b v
  rcases lt_or_ge i 2 with l|l
  · exact ⟨(c.next q.mark le_rfl _ l (by omega) v).1,by omega⟩
  exact q.bound l (first_link q.mark b y v l)

theorem ending (q : EndPoint A e r) (z : 2 < r) (c : Cross A 2 1)
    (t : Trace (A.take e) cs P) (s : P r v)
    (eq : (code y).columns = cs ++ [paircol v]) (n : ℕ)
    (h : ∀ m, m < n → EqualFixed (term q.mark m) (child y m)) :
    Trace (term q.mark n) (code (child y n)).columns P := by
  obtain ⟨_,zs,yc,_⟩ := t.safe
  let X := TBMS.Native.Expr.ofColumns cs
  have xf : X.columns = cs := TBMSY.Band.list_columns _
  have xh : X.columns = .nil :: zs := xf.trans yc
  let b := R5PointAnchor.bare (v+1)
  have kids (j : ℕ) : (code (child y j)).columns = X.columns ++
      R5PointAnchor.blocks zs b X.columns.length 0 j := by
    have f := R5PointAnchor.cut_root xh b j
    have y0 : code y = X.snoc (b.snoc 1 .nil) := by
      apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,xf];rfl
    rw [← y0] at f
    rw [R5PointAnchor.next_code f,TBMSY.Band.list_columns]
  cases n with
  | zero => rw [kids,xf,R5PointAnchor.blocks,List.append_nil,term_zero];exact t
  | succ n =>
    have f := h n (Nat.lt_succ_self _)
    rw [kids,R5PointAnchor.recursion xh,← kids,xf]
    have st : Linked A 2 e := by
      intro i l b
      exact (take_bit.mp (t.chain l (lt_min b (b.trans q.mark.bound)))).2
    rw [← Socket.full f.ready v]; change Trace _ (Socket.run cs v (code (child y n))) P
    apply Trace.part _ _ (q.next z c st n) s
    · rw [shift_rank _ _ c (fun l t => ⟨(q.bound l t).1,by decide⟩),f.eq]
    · rw [term_n];exact border_ge _ _ _
    rw [term_cut _ _ le_rfl];exact t

end
end R5Series.Layer
