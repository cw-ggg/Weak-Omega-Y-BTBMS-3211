import R5ZPhysBTLength

/-! 同额匹配。目标必须确实在 y 高段内，不要求其后体为最低链。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

variable {w p i : ℕ} {S T : Stack} {s : List Key}

theorem Through.lt {x : ℕ} (a : Through S x s p) : x < p := by
  induction a with
  | first h _ => exact h
  | next h _ _ ih => exact ih.trans h

theorem Root.through_y (R : Root w s S T) (hp : p < S.length) (a : Through S w s p) :
    Through T (shiftVal w 1 w) s (shiftVal w 1 p) := by
  induction a with
  | @first p lt h =>
    have b := over_map w 1 h
    rw [← R.read_at hp lt.ne',fees,early_fixed 1 le_rfl R.early] at b
    exact .first ((ker_shiftVal_strictMono w 1) lt) b
  | @next p q lt h a ih =>
    refine .next ((ker_shiftVal_strictMono w 1) lt) ?_ (ih (lt.trans hp))
    rw [R.read_at hp (a.lt.trans lt).ne',moved_parent,h]; rfl

theorem Root.needed_equal (R : Root w s S T) {c : Column} (q : due (row S.length c) i = s)
    (n : Needed S c i w) : Needed T (move w 1 c) i (w+1) := by
  simp only [Needed,q] at n
  simp only [Needed,R.len,moved_inner 1 R.size.le,moved_due,moved_parent,q,fees,
    early_fixed 1 le_rfl R.early]
  rw [← show shiftVal w 1 w = w+1 by rw [shiftVal,if_pos le_rfl]]
  rcases n with h | ⟨p,b,l,u⟩ | late
  · rw [h]; exact .inl rfl
  · rw [b,Option.map_some]
    exact .inr (.inl ⟨_,rfl,(shiftVal_le_D3 w 1 p).trans_lt (Nat.succ_lt_succ l),R.through_y l u⟩)
  · exact absurd R.early late

/-- y 的完整高段为 F，低段为 W。右边实际截到 project w F，左右均未补 C。 -/
theorem equal_project {A B : Stack} {c r : Column} {t : Trail} {j : ℕ} {F H : Forest}
    (W : Stack) (base : Sound (A ++ [c])) (early : Early A.length s) (sorted : Noninc s)
    (high : two < s) (v : View (A.length+1+1) F t j (B.map (move A.length 1)) (move A.length 1 r) H)
    (h : due (row ((A ++ [c]) ++ B).length r) i = s)
    (e : Exit ((A ++ [c]) ++ B) r i A.length) (n : Needed ((A ++ [c]) ++ B) r i A.length)
    (old : let T := crowned A c s B
           let y := A.length+1
           Exit T (move A.length 1 r) i y → Needed T (move A.length 1 r) i y →
           hit (read T y) s → port (read T y) s = false →
           H ≤ shift y (T.length-y) (.node (F.cols ++ W))) :
    project A.length H ≤ shift A.length (((A ++ [c]) ++ B).length-A.length) (project A.length F) := by
  have R := root_stack B base early sorted high
  obtain ⟨a,_,b,d⟩ := R.equal h e
  have u := old a (R.needed_equal h n) b d
  rw [R.len,Nat.add_sub_add_right] at u
  exact v.project_same W _ _ u

end R5Z.PhysBT
