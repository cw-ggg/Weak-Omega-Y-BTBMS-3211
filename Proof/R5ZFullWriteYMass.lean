import R5ZFullWriteYFill
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZFullWriteY
open OmegaY.Normalization.Scale Machine
open R5Z.LetterRun

/-- 将原生解码的散列表换成同一有限集的列表，以便直接内核求值。 -/
def weight (s : Sheet) : ℕ → Weights :=
  Nat.rec (motive := fun _ => Weights) (fun _ => 0) fun i prev p =>
    if p.2 = i then
      1 + ((s.cols i).dedup.map fun q => if p.1 < q.1 then prev q else 0).sum
    else prev p

theorem weight_step (s : Sheet) (i : ℕ) (p : Bit) : weight s (i+1) p =
    if p.2 = i then
      1 + ((s.cols i).dedup.map fun q => if p.1 < q.1 then weight s i q else 0).sum
    else weight s i p := rfl

def digits (s : Sheet) := (List.range s.n).map fun i =>
  1 + ((s.cols i).dedup.map (weight s s.n)).sum

theorem cache_perm (s : Sheet) (i : ℕ) (hi : i < s.n) :
    (distinct (s.cache.cols i)).Perm (s.cols i).dedup := by
  apply List.perm_ext_iff_of_nodup (distinct_nodup _) (List.nodup_dedup _)|>.mpr
  intro p
  simp only [Sheet.cache,fromArray,Array.getElem?_ofFn,dif_pos hi,Option.getD_some,
    in_distinct,List.mem_dedup]

theorem weight_eq (s : Sheet) (i : ℕ) (hi : i ≤ s.n) :
    weights s.cache.cols i = weight s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext p
    rw [weights,weight_step,ih (by omega)]
    simp only [profile,List.map_map,Function.comp_def]
    split
    · exact congrArg (1+·) (((cache_perm s i hi).map _).sum_eq)
    rfl

theorem digits_eq (g : Grid) : R5Z.LetterRun.decode g = digits (restore g) := by
  let s := restore g
  have v : s.cache.n = s.n := by simp [Sheet.cache,fromArray]
  change readQuick s.cache = digits s
  rw [readQuick,totals_eq,v,weight_eq _ _ le_rfl,readAll,digits]
  apply List.map_congr_left
  intro i hi
  exact congrArg (1+·) (((cache_perm s i (List.mem_range.mp hi)).map _).sum_eq)
end R5ZFullWriteY
