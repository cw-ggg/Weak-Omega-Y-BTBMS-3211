import R5ZSupportYAnchor
import R5ZCrownThinMachine

/-! 在实际最高标表中搜索首个无法精确投回的列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.YRestore
open OmegaY.Normalization Scale Table Machine R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
open Letter Letter.SupportY CrownThin
variable {s t v : Expr} {j i n : ℕ}

/-- 除一般 B 格外，在 (B,L) 出现时额外标记 2。取最大值时该格优先级最低。 -/
def marked (R : Sheet) (j i : ℕ) : Bool :=
  decide (2 ≤ i ∧ i < j ∧ cell R j i = some second) ||
  decide (i = 2 ∧ cell R j 1 = some second ∧ cell R j 2 = some G)

/-- 零表示无坏格，真坏格的指标至少为 2。 -/
def bad (R : Sheet) (j : ℕ) := Nat.findGreatest (fun i => marked R j i = true) (j-1)

theorem marked_iff (l : j < len t) (i : ℕ) : marked (input t.val) j i = true ↔ Mark t j i := by
  have eq (k : ℕ) (g : Addr) : cell (input t.val) j k = some g ↔ Slot (code t) k j (some g) :=
    ⟨fun e => e ▸ cell_slot l k,slot_unique (cell_slot l k)⟩
  simp only [marked,Bool.or_eq_true,decide_eq_true_eq,eq,SupportY.Mark]

theorem mark_range (l : 2 < j) (h : Mark t j i) : 2 ≤ i ∧ i < j := by
  rcases h with ⟨a,b,_⟩|⟨rfl,_⟩
  · exact ⟨a,b⟩
  exact ⟨le_rfl,l⟩

theorem bad_eq (a : 2 < j) (l : j < len t) (h : Bad t j i) : bad (input t.val) j = i := by
  refine Nat.findGreatest_eq_iff.mpr ⟨Nat.le_sub_one_of_lt (mark_range a h.1).2,
    fun _ => (marked_iff l i).mpr h.1,?_⟩
  exact fun k b _ m => b.not_ge (h.2 k ((marked_iff l k).mp m))

theorem bad_iff (a : 2 < j) (l : j < len t) :
    bad (input t.val) j = i ∧ i ≠ 0 ↔ Bad t j i := by
  refine ⟨fun ⟨e,h⟩ => ?_,fun b => ⟨bad_eq a l b,by have := (mark_range a b.1).1;omega⟩⟩
  obtain ⟨_,m,k⟩ := Nat.findGreatest_eq_iff.mp e
  refine ⟨(marked_iff l i).mp (m h),fun y v => le_of_not_gt fun lt => ?_⟩
  exact k lt (Nat.le_sub_one_of_lt (mark_range a v).2) ((marked_iff l y).mpr v)

theorem bad_zero (a : 2 < j) (l : j < len t) :
    bad (input t.val) j = 0 ↔ ∀ i, ¬ Mark t j i := by
  rw [bad,Nat.findGreatest_eq_zero_iff]
  refine ⟨fun h i m => ?_,fun h i _ _ e => h i ((marked_iff l i).mp e)⟩
  have r := mark_range a m
  exact h (by omega : 0 < i) (Nat.le_sub_one_of_lt r.2) ((marked_iff l i).mpr m)

/-- 游标 i 是已投回的列数，当前源列号为 i+1。 -/
def advance (w : Word) (R : Sheet) (i : ℕ) : Bool :=
  decide (num w (i+1) ≠ 5) && decide (bad R (i+1) = 0)

def seek (w : Word) (R : Sheet) (i k : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ next x => if advance w R x then next (x+1) else x) k i

theorem advance_iff (a : 2 ≤ i) (l : i+1 < len t) :
    advance t.val (input t.val) i = true ↔ num t.val (i+1) ≠ 5 ∧ ∀ k, ¬ Mark t (i+1) k := by
  rw [advance,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,bad_zero (by omega) l]

theorem seek_eq (g : ReadPrefix t s n) (r : ReturnAt t s n v) {k : ℕ}
    (a : 2 ≤ i) (b : i ≤ n) (width : i+1+k = len t) : seek t.val (input t.val) i k = n := by
  have w := r.width
  induction k generalizing i with
  | zero => change i = n; omega
  | succ k ih =>
    change (if advance t.val (input t.val) i then seek t.val (input t.val) (i+1) k else i) = n
    have e := advance_iff a (by omega : i+1 < len t)
    rcases b.eq_or_lt with rfl|h
    · apply if_neg
      intro c
      obtain ⟨y,z⟩ := e.mp c
      rcases r with ⟨x,_⟩|⟨_,x,_⟩|⟨_,_,_,_,_,x,_⟩
      · omega
      · exact y x
      exact z _ x.1
    rw [if_pos (e.mpr (g.pass a h))]
    exact ih (by omega) h (by omega)

end R5Z.YRestore
