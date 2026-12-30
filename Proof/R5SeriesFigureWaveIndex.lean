import R5SeriesFigureWaveSpan

/-! 两侧均从第一次跌落处起，读连续相等的 4 或双零父号列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Wave
open Fall (Mark four)
open Grid (dbl)
open BTBMS (Forest)
open TBMS.Native (Column)
open R5Translator (EqualRank)
variable {K j r n m : ℕ} {p q s t : Data}

def count {α : Type} [DecidableEq α] (c : α) (l : List α) (k : ℕ) :=
  edge l.length k (fun i => decide (l[i]? ≠ some c)) - k

def countY (y : List ℕ) := count 4 y (spanY y)

def countB (x : Forest) := count (Column.snoc (.snoc .nil 1 .nil) 1 .nil) (R4Validity.enc x).columns (spanB x)

theorem counted {α : Type} [DecidableEq α] {c : α} {l d : List α}
    (a : l.take (d.length+n) = d ++ List.replicate n c)
    (b : l.take (d.length+n+1) ≠ d ++ List.replicate n c ++ [c]) : count c l d.length = n := by
  have le : d.length+n ≤ l.length := by
    have g := congrArg List.length a
    rw [List.length_take,List.length_append,List.length_replicate] at g;omega
  have h (i : ℕ) (k : d.length ≤ i) (m : i < d.length+n) : decide (l[i]? ≠ some c) ≠ true := by
    rw [← List.getElem?_take_of_lt m,a,List.getElem?_append_right k,List.getElem?_replicate,
      if_pos (by omega)];simp
  unfold count
  rcases le.eq_or_lt with e|e
  · rw [edge_all _ (fun i k u => h i k (u.trans_eq e.symm)),← e,Nat.add_sub_cancel_left]
  have q : l[d.length+n]? ≠ some c := by
    intro r;apply b
    rw [List.getElem?_eq_getElem e,Option.some.injEq] at r
    rw [List.take_succ_eq_append_getElem e,a,r]
  rw [edge_at _ (Nat.le_add_right _ _) e (decide_eq_true q) h,Nat.add_sub_cancel_left]

theorem legY {y z : List ℕ} (l : y ≤ z) (u : z < y ++ [4]) :
    z.take y.length = y ∧ z.take (y.length+1) ≠ y ++ [4] := by
  have e := All.take_le u.le y.length
  have k := All.take_le l y.length
  rw [List.take_left] at e;rw [List.take_length] at k
  exact ⟨e.antisymm k,fun h => u.not_ge (h.symm.trans_le (pre_le _ _))⟩

theorem legB (l : s.2 ≤ t.2) (u : t.2 < (four s).2) :
    (cols t).take (width s) = cols s ∧ (cols t).take (width s+1) ≠ cols s ++ [dbl 0 0] := by
  have q : (cut (four s) (width s)).2 = s.2 := by
    apply All.cols_inj (p:=cut (four s) (width s)) (q:=s);rw [cols_cut,Fall.four_cols,Figure.width,List.take_left]
  have g : (cut t (width s)).2 = s.2 := ((All.cut_le u.le _).trans_eq q).antisymm
    ((All.full s le_rfl).symm.trans_le (All.cut_le l _))
  constructor
  · rw [← cols_cut];exact congrArg (fun x => (R4Validity.enc x).columns) g
  intro h
  have f : (cut t (width s+1)).2 = (four s).2 := by
    apply All.cols_inj (p:=cut t (width s+1)) (q:=four s);rw [cols_cut,Fall.four_cols];exact h
  exact u.not_ge (f.symm.trans_le (All.smaller t _))

theorem row_width (s : Data) (n : ℕ) : width (row s n) = width s+n := by
  rw [width,row_cols,List.length_append,List.length_replicate];rfl

theorem row_len (s : Data) (n : ℕ) : (row s n).1.length = s.1.length+n := by
  rw [row,List.length_append,List.length_replicate]

theorem count_eq (fy : spanY t.1 = s.1.length) (fb : spanB t.2 = width s)
    (l : (row s n).2 ≤ t.2) (u : t.2 < (four (row s n)).2)
    (g : (row s n).1 ≤ t.1) (h : t.1 < (four (row s n)).1) :
    countY t.1 = n ∧ countB t.2 = n ∧ t.1.take (s.1.length+n) = (row s n).1 ∧
    (cols t).take (width s+n) = cols (row s n) := by
  obtain ⟨d,k⟩ := legY g h
  obtain ⟨f,e⟩ := legB l u
  rw [row_len] at d k;rw [row_width] at f e
  refine ⟨?_,?_,d,f⟩
  · rw [countY,fy];exact counted d k
  rw [countB,fb];rw [row_cols] at f e
  exact counted (d:=cols s) (c:=dbl 0 0) f e

end R5Series.Figure.Gate.Wave
