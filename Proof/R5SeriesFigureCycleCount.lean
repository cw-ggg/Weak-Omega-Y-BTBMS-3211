import R5SeriesFigureCycleBands

/-! 零次起比较实际前缀。候选下标以本侧大小为界，读法无需展开任一侧。 -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace R5Series.Figure.Gate.Cycle
open R5Translator (EqualRank)
open Fall (Mark Read four)
open Wave (Real peak row)
open BTBMS (Forest)
open TBMS.Native (Column)
variable {K j r n m i : ℕ} {p q s t : Data}

def stageY (y : List ℕ) :=
  edge y.length 0 (fun i => decide (y < (iterate (y.take (spanY y),.empty) (i+1)).1))

def stageB (x : Forest) :=
  edge x.cols.length 0 (fun i => decide (x < (iterate ([],Project.cutB x (spanB x)) (i+1)).2))

def countY (y : List ℕ) := Wave.count 4 y (spanY y+2*stageY y)

def countB (x : Forest) := Wave.count (Column.snoc (.snoc .nil 1 .nil) 1 .nil)
  (R4Validity.enc x).columns (spanB x+2*stageB x)

theorem fst_iter (e : s.1 = t.1) (n : ℕ) : (iterate s n).1 = (iterate t n).1 := by
  induction n with
  | zero => exact e
  | succ n ih => simp only [iterate_succ,peak,ih]

theorem snd_iter (e : s.2 = t.2) (n : ℕ) : (iterate s n).2 = (iterate t n).2 := by
  induction n with
  | zero => exact e
  | succ n ih => simp only [iterate_succ,peak,ih]

theorem stage (b : Mark K j r p s) (a : Real K t) (e : slice t = s)
    (l : (iterate s n).2 ≤ t.2) (u : t.2 < (iterate s (n+1)).2)
    (v : n < t.1.length) (w : n < width t) : stageY t.1 = n ∧ stageB t.2 = n := by
  have g (i : ℕ) := fst_iter (s:=(t.1.take (spanY t.1),.empty)) (t:=s) (by have f0 := congrArg Prod.fst e;exact f0) (i+1)
  have h (i : ℕ) := snd_iter (s:=([],Project.cutB t.2 (spanB t.2))) (t:=s) (by have f0 := congrArg Prod.snd e;exact f0) (i+1)
  rw [Nest.Floor.wide] at w
  refine ⟨edge_at _ (Nat.zero_le _) v ?_ ?_,edge_at _ (Nat.zero_le _) w ?_ ?_⟩
  · rw [g];exact decide_eq_true (a.upper (blocks b _).matched.1 u)
  · intro i _ m;rw [g];exact mt of_decide_eq_true (a.lower (blocks b _).matched.1
      (((order b).monotone (by omega : i+1 ≤ n)).trans l)).not_gt
  · rw [h];exact decide_eq_true u
  intro i _ m;rw [h];exact mt of_decide_eq_true (((order b).monotone (by omega : i+1 ≤ n)).trans l).not_gt

structure Position (j n m : ℕ) (p s t : Data) : Prop extends Read j p s t where
  left_stage : stageY t.1 = n
  right_stage : stageB t.2 = n
  left_count : countY t.1 = m
  right_count : countB t.2 = m
  first_len : spanY t.1 = s.1.length
  second_len : spanB t.2 = width s
  first_pre : t.1.take (point s n m).1.length = (point s n m).1
  second_pre : (cols t).take (width (point s n m)) = cols (point s n m)

theorem position (b : Mark K j r p s) (a : Real K t) (l : (point s n m).2 ≤ t.2)
    (h : t.2 < (four (point s n m)).2) : Position j n m p s t := by
  have l' := (lower b n m).trans l
  have h' := h.trans (ceiling b n m)
  obtain ⟨d,g,k⟩ := known b a ((initial b n).trans l') (h'.trans (inside b _).2).le
  obtain ⟨v,w⟩ := (floor b n m).matched
  obtain ⟨y,z⟩ := Wave.legY (a.lower v l) (a.upper w h)
  obtain ⟨f,u⟩ := Wave.legB l h
  have yw := congrArg List.length y
  have fw := congrArg List.length f
  rw [List.length_take,point_len] at yw
  rw [List.length_take,← Figure.width,← Figure.width,point_width] at fw
  have r0 := (Zero.lower b.short.1).1
  have r1 := b.short.1.1.positive
  obtain ⟨i,o⟩ := stage b a d.pre l' h' (by omega) (by omega)
  refine ⟨d,i,o,?_,?_,g,k,y,f⟩
  · rw [countY,g,i,← iter_len];rw [point,Wave.row_len] at y z;exact Wave.counted y z
  rw [countB,k,o,← iter_width]
  rw [point,Wave.row_width,Wave.row_cols] at f u
  exact Wave.counted (d:=cols (iterate s n)) (c:=Grid.dbl 0 0) f u

end R5Series.Figure.Gate.Cycle
