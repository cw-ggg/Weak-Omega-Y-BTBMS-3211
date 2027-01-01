import R5ZFullPairRankNative

set_option autoImplicit false
namespace R5ZFullTowerBT
open BTBMS R5ZFullPairRank

/-- 第 i+1 列，i+1 个各自独立的双宿主。 -/
def cap (i : ℕ) : Column := List.replicate (i+1) (pair i)

/-- 从父号 q 开始，余 m 个整冠，最后一行付单位尾。 -/
def rows (q m : ℕ) : List Column :=
  Nat.rec (motive := fun _ => ℕ → List Column) (fun i => [row i (i-1) true])
    (fun _ next i => cap i :: next (i+1)) m q

theorem rows_zero (q : ℕ) : rows q 0 = [row q (q-1) true] := rfl

theorem rows_succ (q m : ℕ) : rows q (m+1) = cap q :: rows (q+1) m := rfl

def table (k : ℕ) : Forest := .node ([] :: rows 0 (k+1))

end R5ZFullTowerBT
