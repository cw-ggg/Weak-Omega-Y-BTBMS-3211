import R5ZHistGrowthWrite
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 初表只收一次候选，每个实际末槽已经见证其全部后续增长键。 -/
theorem Ladder.keys (u : Ladder 0 n R) (j : ℕ) (l : n ≤ j) (b : j < n+R.length) :
    fee (j+3) ∈ menu 0 (forest R) := by
  let i := j-n
  have e : n+i=j := by unfold i;omega
  have t : i < R.length := by omega
  have eq : R = R.take i ++ R[i]::R.drop (i+1) := split_get (List.getElem?_eq_getElem t)
  have h := (u.slot eq).1
  rw [List.length_take,min_eq_left t.le,e] at h
  have f : ((forest R).cols.head?.bind fun a => PhysBT.parent (priceRow 1 a) 0) = some 0 := by
    cases u with
    | nil => contradiction
    | step => rfl
  rw [menu,if_pos f]
  have atrow : Place 1 (forest R) (R.take i) R[i] (PhysBT.body (1+(R.take i).length) (R.drop (i+1))) := by
    conv => arg 2;rw [eq]
    exact here 1 (R.take i) R[i] (R.drop (i+1))
  rw [h] at atrow
  let z := 1 + (R.take i).length
  have last : (priceRow z (bar (0+i) (j+3)))[j+2]? = some (0+i,Tree.empty) := by
    rw [row_eq,bill,List.getElem?_map,fee,List.getElem?_replicate];simp
  have full : due (priceRow z (bar (0+i) (j+3))) (j+2) = fee (j+3) := by
    rw [due,cutQuery,row_eq,keys_bill,fee,List.take_replicate,min_self];exact nu_of_noninc (sorted_fee _)
  rw [← full]
  exact actual_key atrow last (full.symm ▸ high_fee j) (full.symm ▸ early_fee _ _)

structure Record (n m : ℕ) (t : Patch) : Prop where
  fee_eq : t.fee = fee (n+3)
  next : t.result 0 = t.new
  shape : Ladder 0 (n+1) t.new.cols
  length : n+1+t.new.cols.length = m

end R5Z.HistGrowth
