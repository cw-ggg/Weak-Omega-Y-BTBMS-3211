import Mathlib.Data.Finset.Sort

/-!
`cpp/src/tiers.cpp` 的次数压紧。`bt = false` 代表从弱词读到等级，
`bt = true` 代表从普通表读到等级。按升序遍历，剩余的坐标都相对上一个点。
-/
namespace R5ZCheck.Gaps

/-- 同一组实际等级，两端都把 0 和 1 补入。 -/
def grid (ls : List ℕ) : List ℕ := (0 :: 1 :: ls).toFinset.sort (· ≤ ·)

/-- 只在用到的等级上取值。 -/
def imageFrom (p : ℕ) (l : List ℕ) (x : ℕ) : ℕ :=
  l.foldr (fun a tail q => if a ≤ x then min (a-q) 2 + tail a else 0)
    (fun _ => 0) p

theorem image_cons (p a : ℕ) (l : List ℕ) (x : ℕ) : imageFrom p (a :: l) x =
    if a ≤ x then min (a-p) 2 + imageFrom a l x else 0 := rfl

/-- 删掉的区间长度在短坐标上的补偿。普通向的切口在 +2，弱向在 +1。 -/
def extra (bt : Bool) (p : ℕ) (l : List ℕ) (x : ℕ) : ℕ :=
  l.foldr (fun a tail q y => (if (if bt then 2 else 1) ≤ y then (a-q)-2 else 0) +
    tail a (y - min (a-q) 2)) (fun _ _ => 0) p x

theorem extra_cons (bt : Bool) (p a : ℕ) (l : List ℕ) (x : ℕ) :
    extra bt p (a :: l) x = (if (if bt then 2 else 1) ≤ x then (a-p)-2 else 0) +
      extra bt a l (x - min (a-p) 2) := rfl

def image (ls : List ℕ) := imageFrom 0 (grid ls)

def expand (bt : Bool) (ls : List ℕ) (x : ℕ) := x + extra bt 0 (grid ls) x

theorem extra_zero (bt : Bool) (p : ℕ) (l : List ℕ) : extra bt p l 0 = 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => cases bt <;> simp [extra_cons, ih]

theorem extra_mono (bt : Bool) (p : ℕ) (l : List ℕ) {x y : ℕ} (h : x ≤ y) :
    extra bt p l x ≤ extra bt p l y := by
  induction l generalizing p x y with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [extra_cons, extra_cons]
    refine Nat.add_le_add ?_ (ih a (Nat.sub_le_sub_right h _))
    split_ifs <;> omega

theorem strict (bt : Bool) (ls : List ℕ) {x y : ℕ} (h : x < y) :
    expand bt ls x < expand bt ls y := Nat.add_lt_add_of_lt_of_le h (extra_mono _ _ _ h.le)

/-- 对任意坐标，两个切口相差一。 -/
theorem extra_offset (p : ℕ) (l : List ℕ) (x : ℕ) :
    extra true p l (x+1) = extra false p l x := by
  induction l generalizing p x with
  | nil => rfl
  | cons a l ih =>
    rw [extra_cons, extra_cons]
    congr 1
    · simp
    by_cases e : min (a-p) 2 ≤ x
    · rw [show x+1 - min (a-p) 2 = (x - min (a-p) 2) + 1 by omega, ih]
    rw [Nat.sub_eq_zero_of_le (by omega : x + 1 ≤ min (a-p) 2),
      Nat.sub_eq_zero_of_le (by omega : x ≤ min (a-p) 2), extra_zero, extra_zero]

theorem offset (ls : List ℕ) (x : ℕ) : expand true ls (x+1) = expand false ls x + 1 := by
  rw [expand, expand, extra_offset]; omega

theorem image_stop (p : ℕ) (l : List ℕ) (x : ℕ) (h : ∀ a ∈ l, x < a) :
    imageFrom p l x = 0 := by
  cases l with
  | nil => rfl
  | cons a l => rw [image_cons, if_neg (h a (.head _)).not_ge]

theorem undo (bt : Bool) (p : ℕ) (l : List ℕ) (x : ℕ) (h : x ∈ l)
    (s : l.Pairwise (· < ·)) (b : ∀ a ∈ l, p ≤ a) :
    p + imageFrom p l x + extra bt p l (imageFrom p l x) = x := by
  induction l generalizing p with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨gt, t⟩ := List.pairwise_cons.mp s
    have pa := b a (.head _)
    have ax : a ≤ x := by
      rcases List.mem_cons.mp h with e|m
      · exact e.ge
      · exact (gt x m).le
    rw [image_cons, if_pos ax, extra_cons, Nat.add_sub_cancel_left]
    have next : a + imageFrom a l x + extra bt a l (imageFrom a l x) = x := by
      rcases List.mem_cons.mp h with rfl|m
      · rw [image_stop _ _ _ gt, extra_zero, Nat.add_zero]
      · exact ih a m t (fun u hu => (gt u hu).le)
    have bound : (if bt then 2 else 1) ≤ (2 : ℕ) := by split <;> decide
    split_ifs <;> omega

theorem supported (ls : List ℕ) {x : ℕ} : x ∈ grid ls ↔ x = 0 ∨ x = 1 ∨ x ∈ ls := by
  simp [grid]

theorem roundtrip (bt : Bool) {ls : List ℕ} {x : ℕ} (h : x ∈ grid ls) :
    expand bt ls (image ls x) = x := by
  have a := undo bt 0 (grid ls) x h (Finset.sortedLT_sort _).pairwise
    (fun a _ => Nat.zero_le a)
  rw [Nat.zero_add] at a
  exact a

theorem plus_one {ls : List ℕ} {x : ℕ} (h : x ∈ grid ls) :
    expand true ls (image ls x + 1) = x + 1 := by rw [offset, roundtrip false h]

theorem order {ls : List ℕ} {x y : ℕ} (a : x ∈ grid ls) (b : y ∈ grid ls) :
    image ls x < image ls y ↔ x < y := by
  have s : StrictMono (expand true ls) := fun _ _ h => strict _ _ h
  rw [← s.lt_iff_lt, roundtrip true a, roundtrip true b]

theorem adjacency {ls : List ℕ} {x y : ℕ} (a : x ∈ grid ls) (b : y ∈ grid ls) :
    image ls x + 1 = image ls y ↔ x + 1 = y := by
  have s : StrictMono (expand true ls) := fun _ _ h => strict _ _ h
  rw [← s.injective.eq_iff, plus_one a, roundtrip true b]

theorem predecessor {ls : List ℕ} {x : ℕ} (h : x ∈ grid ls) :
    expand false ls (image ls x - 1) = x - 1 := by
  have e := roundtrip true h
  by_cases t : image ls x = 0
  · rw [t,expand,extra_zero] at e
    rw [t,expand,Nat.zero_sub,extra_zero];omega
  have r := offset ls (image ls x - 1)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero t), e] at r
  omega

theorem bound (p : ℕ) (l : List ℕ) (x : ℕ) : imageFrom p l x ≤ 2 * l.length := by
  induction l generalizing p with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [image_cons, List.length_cons]
    have h := ih a
    split <;> omega

theorem restore_list (bt : Bool) (ls : List ℕ) :
    (ls.map (image ls)).map (expand bt ls) = ls := by
  rw [List.map_map]
  exact ((List.map_inj_left (g := id) (l := ls) (f := expand bt ls ∘ image ls)).mpr fun _ h =>
    roundtrip bt ((supported ls).mpr (.inr (.inr h)))).trans (List.map_id _)

end R5ZCheck.Gaps
