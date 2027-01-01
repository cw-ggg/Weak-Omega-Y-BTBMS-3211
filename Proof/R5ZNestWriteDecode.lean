import R5ZNestWriteFill
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZNestWrite
open R5Z R5Z.LetterRun R5ZFullWriteY
open OmegaY.Normalization.Scale Table Machine
open R5ZZoneYRun (fullHead)

/-- 只要前六列不变，高行末端的空格对列展开没有贡献。 -/
theorem expand_high (k : ℕ) (M N : Mat) (h : ∀ i, i < 6 → M i = N i) :
    expandLine M (6+k) (high k) = expandLine N 6 (high 0) := by
  rw [expandLine,expandLine,List.range_add,List.flatMap_append]
  refine (congrArg₂ List.append ?_ ?_).trans (List.append_nil _)
  · apply List.flatMap_congr
    intro i hi
    have l := List.mem_range.mp hi
    rw [h i l,high,high,List.getElem?_append_left (by exact l),
      List.getElem?_append_left (l₂:=List.replicate 0 (none : Option Addr)) (by exact l)]
  apply List.flatMap_eq_nil_iff.mpr
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  rw [high,List.getElem?_append_right (by exact Nat.le_add_right 6 j),List.getElem?_replicate]
  split_ifs <;> rfl

theorem expanded (n k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i < 6+k) :
    expandRows (grid n) (6+k) i = (restore (grid 1)).cols (min i 6) := by
  induction k generalizing i with
  | zero =>
    rw [min_eq_left (by omega)]
    change expandRows (grid n) 6 i = setAt (expandRows (grid 1) 6) 6 _ i
    rw [setAt,if_neg (by omega)];rfl
  | succ k ih =>
    rw [←Nat.add_assoc,expandRows,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,setAt]
    split
    · subst i
      have a : (grid n)[6+k]? = some (high k) := by
        rw [grid,List.getElem?_append_right (by exact Nat.le_add_right 6 k)]
        change ((List.range n).map high)[6+k-6]? = _
        rw [Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_range hk];rfl
      rw [a,Option.getD_some,min_eq_right (by omega)]
      apply expand_high k _ (restore (grid 1)).cols
      intro j l
      exact (ih (by omega) j (by omega)).trans (congrArg (restore (grid 1)).cols (min_eq_left l.le))
    exact ih (by omega) _ (by omega)

theorem columns (n i : ℕ) (hi : i < 6+n) :
    (restore (grid n)).cols i = (restore (grid 1)).cols (min i 6) := by
  change expandRows (grid n) (grid n).length i = _
  rw [grid_size];exact expanded n n le_rfl i hi

theorem early_weights (n k : ℕ) (hk : k ≤ 6) :
    weight (restore (grid n)) k = weight (restore (grid 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext p
    rw [weight_step,weight_step,columns n k (by omega),min_eq_left (by omega),ih (by omega)]

theorem fixed_weight (n : ℕ) (p : Bit) (hp : p.2 < 6) :
    weight (restore (grid n)) (6+n) p = weight (restore (grid 1)) 7 p := by
  have a (m k : ℕ) : weight (restore (grid m)) (6+k) p = weight (restore (grid 1)) 6 p := by
    induction k with
    | zero => rw [Nat.add_zero,early_weights m 6 le_rfl]
    | succ k ih => rw [←Nat.add_assoc,weight_step,if_neg (by omega),ih]
  exact (a n n).trans (a 1 1).symm

def digit (n i : ℕ) := 1 + (((restore (grid n)).cols i).dedup.map
    (weight (restore (grid n)) (6+n))).sum

theorem digit_eq (n i : ℕ) (hi : i < 6+n) : digit n i = digit 1 (min i 6) := by
  have bound : ∀ j ∈ List.range 7, ∀ p ∈ (restore (grid 1)).cols j, p.2 < 6 := by decide +kernel
  rw [digit,digit,columns n i hi]
  apply congrArg (1+·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact fixed_weight n p (bound _ (List.mem_range.mpr (by omega)) _ (List.mem_dedup.mp hp))

theorem digits_list (n : ℕ) : decode (grid n) = (List.range (6+n)).map (digit n) := by
  rw [digits_eq,R5ZFullWriteY.digits,show (restore (grid n)).n = 6+n from grid_size n];rfl

theorem extra_digit : digit 1 6 = 28 := by
  have e : decode (grid 1) = [1,2,4,8,13,20,28] := R5ZEvenY.extended_digits true
  rw [digits_list] at e
  have t := congrArg (fun w : List ℕ => w[6]?) e
  rw [List.getElem?_map,List.getElem?_range (by decide),Option.map_some] at t
  exact Option.some.inj t

theorem decoded (n : ℕ) :
    decode (grid n) = fullHead ([4,8,13,20] ++ List.replicate n 28) := by
  induction n with
  | zero => exact R5ZEvenY.extended_digits false
  | succ n ih =>
    have e : (List.range (6+n)).map (digit (n+1)) = (List.range (6+n)).map (digit n) := by
      apply List.map_congr_left
      intro i m
      have h := List.mem_range.mp m
      rw [digit_eq _ _ (by omega),digit_eq n i h]
    rw [digits_list,←Nat.add_assoc,List.range_succ,List.map_append,e,←digits_list,ih,
      List.map_singleton,digit_eq _ _ (by omega),min_eq_right (by omega),extra_digit,
      List.replicate_succ'];rfl
end R5ZNestWrite
