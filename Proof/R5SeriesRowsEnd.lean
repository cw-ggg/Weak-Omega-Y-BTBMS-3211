import R5SeriesRowsRel

/-! 末端对齐后的公开复制与双头根的消去。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code child Live rank_limit smaller)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Layer (EndPoint Points After)
open Grid (H GH)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {e r x n a i j k d m v : ℕ} {h g : Addr} {f : ℕ → ℕ}
  {u : Family} {δ : Bool} {P : Points} {cs : List TBMS.Native.Column} {y : Cut}

theorem ending (q : EndPoint A e r) (z : 2 < r) (c : Cross A 2 1)
    (t : Trace δ (A.take e) cs P) (s : P r v)
    (small : Smaller δ A) (w : A.n = e+1) (eq : (code y).columns = cs ++ [Grid.dbl v 0]) (n : ℕ)
    (h : ∀ m, m < n → Trace δ (term q.mark m) (code (child y m)).columns P) :
    Trace δ (term q.mark n) (code (child y n)).columns P := by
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
    rw [← Socket.full f.ready v]; change Trace δ _ (Socket.run cs v (code (child y n))) P
    apply Trace.part _ _ (Layer.EndPoint.next q z c st n) s
    · rw [shift_rank _ _ c (fun l t => ⟨(q.bound l t).1,by decide⟩)]
      exact small (lt_wt (term_step q.mark w le_rfl n)) f rfl
    · rw [term_n];exact border_ge _ _ _
    rw [term_cut _ _ le_rfl];exact t

theorem corner (w : A.n = e+1) (c : Cross A 2 1) (t : Trace δ (A.take e) cs P)
    (q : EndPoint A e r) (s : P r v) (eq : (code y).columns = cs ++ [Grid.dbl v 0])
    (h : Smaller δ A) : Rel δ (wt 2 A) (R y) := by
  rcases q.lower.eq_or_lt with l|l
  · subst r
    obtain rfl := (t.num s).2.mp rfl
    exact bare_solve w c t q eq h
  have o : code y = (TBMS.Native.Expr.ofColumns cs).snoc (Grid.dbl v 0) := by
    apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,TBMSY.Band.list_columns]
  have live : Live (code y) := ⟨_,_,_,_,o⟩
  have m (n : ℕ) : Trace δ (term q.mark n) (code (child y n)).columns P := by
    induction n using Nat.strong_induction_on with
    | h n ih => exact ending q l c t s h w eq n ih
  rw [wt_limit q.mark w le_rfl,rank_limit live]
  exact Rel.lim (fun n => h (lt_wt (term_step q.mark w le_rfl n)) (m n) rfl)

theorem aligned (w : A.n = e+1) (c : Cross A 2 1) (t : Trace δ (A.take e) cs P)
    (q : Mark δ A e (j+1) f (j+1) u) (s : PointsTo P (j+1) u)
    (p : A.Peak e (Row (f j)) (u j).1) (eq : (code y).columns = cs ++ [heads (j+1) u])
    (h : Smaller δ A) : Rel δ (wt 2 A) (R y) := by
  have j0 := q.double
  rcases (t.num (s (Nat.lt_succ_self j))).1.eq_or_lt with l|l
  · have j' : j = 1 := by
      by_contra z
      have o := q.lines.sorted (show 1 < j by omega) (Nat.lt_succ_self j)
      rw [q.lines.one] at o
      have b : f j ≤ (u j).1 := Table.le p.bit
      omega
    subst j
    have v := (t.num (s (by decide : 1 < 2))).2.mp l.symm
    rw [q.lines.one,← l] at p
    have a := s (by decide : 0 < 2)
    obtain ⟨B,k,b,o,d,y',y0⟩ := adjust w c q p (t.num a).1
    have f0 : heads (1+1) u = Grid.dbl (u 0).2 0 := by rw [snoc,v];rfl
    rw [f0] at eq
    have r := corner k b (by rw [o];exact t) y' a eq (fun {_} p => h (p.trans_le d))
    cases δ
    · exact (show R y ≤ wt 2 B from r).trans d
    rw [← y0 rfl];exact r
  have o : code y = (TBMS.Native.Expr.ofColumns cs).snoc (heads (j+1) u) := by
    apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,TBMSY.Band.list_columns]
  rw [snoc] at o
  have live : Live (code y) := ⟨_,_,_,_,o⟩
  rw [wt_limit p w l.le,rank_limit live]
  apply Rel.lim
  intro n
  obtain ⟨_,r⟩ := t.repeat s l c q p eq n
  exact h (lt_wt (term_step p w l.le n)) r rfl

theorem mark_solve (w : A.n = e+1) (c : Cross A 2 1) (t : Trace δ (A.take e) cs P)
    (q : Mark δ A e n f m u) (s : PointsTo P m u) (eq : (code y).columns = cs ++ [heads m u])
    (h : Smaller δ A) : Rel δ (wt 2 A) (R y) := by
  have n0 := q.lines.two
  have m0 := q.double
  cases δ with
  | false =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨B,w',c',o,d,p,z⟩ := q.tune w c
    have u' := aligned w' c' (by rw [o];exact t) z s p eq (fun {_} p => h (p.trans_le d))
    exact (show R y ≤ wt 2 B from u').trans d
  | true =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have l : j+1 ≤ m := q.width
    obtain ⟨z,e',d⟩ := truncate eq l (Nat.succ_pos _)
    have q' : Mark true A e (j+1) f (j+1) u :=
      ⟨q.lines,n0,show j+1 ≤ j+1 from le_rfl,fun b w => q.reaches b (w.trans_le l),
        fun t {_ _} b w => q.nearest t b (w.trans_le l)⟩
    exact (show wt 2 A ≤ R z from aligned w c t q' (fun ⦃_⦄ b => s (b.trans_le l)) q.pivot e' h).trans d

end
end R5Series.Rows
