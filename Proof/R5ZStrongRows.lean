import R5ZLetterStrong
import ScaleAlgoTotals

/-! 末数已降一时的开根。整列存全部真位，`strength` 取出每一格的最大地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.StrongRun
open OmegaY.Normalization Scale Table Machine R5Series
open OneY.Normalization (push)
open OmegaY.Expansion Dynamics
open R5Z.Letter (Split)

variable {A B : Table} {R : Sheet} {M : Mat} {x i j : ℕ} {s t : Expr}

/-- 只使用两个前驱表，零列为空，第一列有且仅有最低地址。 -/
structure Shift (A B : Table) : Prop where
  nonempty : 0 < A.n
  width : B.n = A.n + 1
  link : B G 0 1
  cap : ∀ {k}, B k 0 1 → k ≤ G
  slide : A.Slide B 0 1 A.n

/-- `Split.digits` 的带首列版本。对两端均先取末数的前驱。 -/
theorem predecessors (u : Split (code s) (code t) 0 G x) :
    ∃ (m n : ℕ) (r v : Expr),
      s.val = s.val.take x ++ [m+2] ∧ r.val = s.val.take x ++ [m+1] ∧
      Shift (code r) (code v) ∧
      v.val = t.val.take (x+1) ++ [n+1] ∧ t.val = t.val.take (x+1) ++ [n+2] := by
  obtain ⟨_,_,_,_,p,q,h⟩ := u.lower
  obtain ⟨r,m,b,z,f⟩ := R5Global.last_peak ((code_n _).symm.trans u.left) p
  obtain ⟨v,n,c,y,e⟩ := R5Global.last_peak ((code_n _).symm.trans u.width) q
  refine ⟨m,n,r,v,f,z,?_,y,e⟩
  rw [← b,← c]
  refine ⟨by rw [p.down_n];omega,by rw [p.down_n,q.down_n],?_,?_,?_⟩
  · exact (q.down_same (Nat.succ_lt_succ u.cut)).mpr u.link
  · intro k a
    exact u.cap ((q.down_same (Nat.succ_lt_succ u.cut)).mp a)
  rw [p.down_n];exact h

/-- 以空列和单根列起头，再从左到右复制第 1 列直到末列。 -/
def insertRoot (R : Sheet) : Sheet :=
  ⟨R.n + 1, Machine.duplicate R.cols 0 G R.n⟩

theorem Shift.shows (u : Shift A B) (v : Shows A M A.n) (l : 0 < j) (b : j ≤ A.n) :
    Shows B (Machine.duplicate M 0 G j) (j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|r
    · rw [duplicate_init (by decide)]
      have a : Shows B M 1 := by
        intro j h k i
        exact iff_of_false (fun m => by have := Table.lt ((v (h.trans_le b)).mp m);omega)
          (fun m => by have := Table.lt m;omega)
      apply a.add
      intro k i
      have z := a Nat.zero_lt_one
      rw [List.mem_append,z.mem,through_iff z (loc u.link)]
      constructor
      · rintro (p|⟨rfl,g,d⟩)
        · exact (Nat.not_lt_zero _ (Table.lt p)).elim
        exact Table.lower u.link g d
      intro p
      obtain rfl : i = 0 := by have := Table.lt p;omega
      exact .inr ⟨rfl,loc p,u.cap p⟩
    have w := ih r (Nat.le_of_succ_le b)
    rw [Machine.duplicate,if_neg r.not_ge]
    exact w.add (copy_eq (u.slide.restrict b) w r (v b))

theorem Shift.records (u : Shift A B) (v : Records A R) : Records B (insertRoot R) := by
  refine ⟨by rw [insertRoot,u.width,v.len],?_⟩
  rw [insertRoot,u.width,v.len]
  exact u.shows v.shows u.nonempty le_rfl

/-- 空格在可执行表中用 `none` 表示。 -/
theorem empty_cell {C : Col} (r : Reads A j C) (u : ¬ A.Touch i j) :
    strength C i = none := by
  cases e : strength C i with
  | none => rfl
  | some k => exact (u (touch (strength_bit r e))).elim

/-- 对应 `moved(h,0,1)`，包含所有空格。 -/
theorem Shift.moved (u : Shift A B) (r : Records A R) (l : j < A.n) (i : ℕ) :
    strength ((insertRoot R).cols (j+1)) (i+1) =
      (strength (R.cols j) i).map (Addr.map (push 0 1)) := by
  have w := (u.records r).shows (j:=j+1) (by rw [u.width];omega)
  have v := r.shows l
  by_cases p : A.Touch i j
  · obtain ⟨h,b⟩ := p.edge
    have f := (u.slide.edge l).mpr b
    rw [push_right (Nat.zero_le i),push_right (Nat.zero_le j)] at f
    rw [strength_eq w f,strength_eq v b];rfl
  have f := u.slide.path (i:=i) l
  rw [push_right (Nat.zero_le i),push_right (Nat.zero_le j)] at f
  rw [empty_cell w (mt f.mp p),empty_cell v p];rfl

/-- 额外的第零格正好是旧第零格与 `G` 取小。 -/
theorem Shift.clipped (u : Shift A B) (r : Records A R) (l : j < A.n) (b : 0 < j) :
    strength ((insertRoot R).cols (j+1)) 0 = (strength (R.cols j) 0).map (min G) := by
  have w := (u.records r).shows (j:=j+1) (by rw [u.width];omega)
  have v := r.shows l
  have g : Scale.Group (push 0 1) 0 0 := ⟨Nat.zero_le _,fun ⦃_⦄ k => (Nat.not_lt_zero _ k).elim⟩
  have f {k : Addr} := u.slide.member (g:=k) l b g
  simp only [push_right (Nat.zero_le j),push_at] at f
  by_cases p : A.Touch 0 j
  · obtain ⟨h,d⟩ := p.edge
    have t := u.slide.carry l d.bit
    have a : Edge B 0 (j+1) G := by
      refine ⟨f.mpr ⟨.inr u.link,h,d.bit,minG t⟩,?_⟩
      intro k y
      rcases (f.mp y).1 with ⟨e,_⟩|q
      · omega
      exact u.cap q
    rw [strength_eq w a,strength_eq v d,Option.map_some,min_eq_left (minG d.bit)]
  have q : ¬ B.Touch 0 (j+1) := by
    rintro ⟨k,y⟩
    obtain ⟨h,d,_⟩ := (f.mp y).2
    exact p (touch d)
  rw [empty_cell w q,empty_cell v p];rfl

/-- 三角表的一行，只读每格最高地址。 -/
def row (R : Sheet) (j : ℕ) := (List.range j).map (strength (R.cols j))

def rows (R : Sheet) := (List.range R.n).map (row R)

def moveRow (c : List (Option Addr)) :=
  (c.headD none).map (min G) :: c.map (Option.map (Addr.map (push 0 1)))

/-- 对应快照中从 `Table a{{}, {L}}` 开始的循环。 -/
def moveTable (a : List (List (Option Addr))) :=
  [] :: [some G] :: a.tail.map moveRow

theorem Shift.row_eq (u : Shift A B) (r : Records A R) (l : j < A.n) (b : 0 < j) :
    row (insertRoot R) (j+1) = moveRow (row R j) := by
  have head : (row R j).headD none = strength (R.cols j) 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    rw [row,List.range_succ_eq_map,List.map_cons,List.headD_cons]
  rw [moveRow,head,row,List.range_succ_eq_map,List.map_cons,u.clipped r l b]
  congr 1
  rw [row,List.map_map,List.map_map]
  exact List.map_congr_left fun i _ => u.moved r l i

theorem Shift.table_eq (u : Shift A B) (r : Records A R) :
    rows (insertRoot R) = moveTable (rows R) := by
  have w := (u.records r).shows (j:=1) (by rw [u.width];exact Nat.succ_lt_succ u.nonempty)
  have a : row (insertRoot R) 1 = [some G] := by
    have e := strength_eq w (show Edge B 0 1 G from ⟨u.link,fun ⦃_⦄ y => u.cap y⟩)
    exact congrArg (fun h => [h]) e
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero u.nonempty.ne'
  have f : (insertRoot R).n = R.n + 1 := rfl
  rw [rows,f,rows,r.len,h,List.range_succ_eq_map,List.range_succ_eq_map]
  simp only [moveTable,List.map_cons,List.tail_cons,List.map_map,a]
  change [] :: [some G] :: _ = [] :: [some G] :: _
  congr 2
  apply List.map_congr_left
  intro i b
  exact u.row_eq r (by rw [h];exact Nat.succ_lt_succ (List.mem_range.mp b)) (Nat.succ_pos i)

end R5Z.StrongRun
