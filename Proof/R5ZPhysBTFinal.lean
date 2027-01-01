import R5ZPhysBTEnd
import R5ZPhysBTNames

/-! (6.8) 的保留列接上实际末路最小性。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

/-- 完整保留的目标列。上取允许在本列后体中任意深度首次遇到旧号。 -/
theorem kept_closed {A B : Stack} {c r : Column} {s : List Key} {x i : ℕ}
    {D V G : Forest} {log : List (List Key × Forest)}
    (base : Sound (A ++ [c])) (early : Early A.length s) (sorted : Noninc s) (high : two < s)
    (hx : x ≤ A.length) (times : ∀ e ∈ log, Early x e.1)
    (lo : x = A.length → due (row ((A ++ [c]) ++ B).length r) i < s)
    (e : Exit ((A ++ [c]) ++ B) r i x) (n : Needed ((A ++ [c]) ++ B) r i x)
    (old : let T := crowned A c s B
           Exit T (move A.length 1 r) i x → Needed T (move A.length 1 r) i x →
           Bound x D log T (move A.length 1 r) i V)
    (endPath : Closes (((A ++ [c]) ++ B) ++ [r]) (project A.length V) G)
    (closed : let S := (A ++ [c]) ++ B
              Sealed (S ++ [r]) (shift x (S.length-x) (history D log (due (row S.length r) i)))) :
    Bound x D log ((A ++ [c]) ++ B) r i G :=
  (endPath.le_iff closed).mpr ((root_stack B base early sorted high).kept hx times lo e n old)

/-- 同额时两边均补 C；右边只取本次投影出的高段，未借其后任何低孩子。 -/
theorem equal_closed {A B : Stack} {c r : Column} {s : List Key} {i : ℕ}
    {t : Trail} {j : ℕ} {F H G D : Forest} (W : Stack)
    (base : Sound (A ++ [c])) (early : Early A.length s) (sorted : Noninc s) (high : two < s)
    (v : View (A.length+1+1) F t j (B.map (move A.length 1)) (move A.length 1 r) H)
    (h : due (row ((A ++ [c]) ++ B).length r) i = s)
    (e : Exit ((A ++ [c]) ++ B) r i A.length) (n : Needed ((A ++ [c]) ++ B) r i A.length)
    (old : let T := crowned A c s B
           let y := A.length+1
           Exit T (move A.length 1 r) i y → Needed T (move A.length 1 r) i y →
           hit (read T y) s → port (read T y) s = false →
           H ≤ shift y (T.length-y) (.node (F.cols ++ W)))
    (leftEnd : Closes (((A ++ [c]) ++ B) ++ [r]) (project A.length H) G)
    (rightEnd : Closes (A ++ [c]) (project A.length F) D)
    (closed : let S := (A ++ [c]) ++ B
              Sealed (S ++ [r]) (shift A.length (S.length-A.length) D)) :
    G ≤ shift A.length (((A ++ [c]) ++ B).length-A.length) D := by
  apply (leftEnd.le_iff closed).mpr
  exact (equal_project W base early sorted high v h e n old).trans (shift_le_shift_D3 _ _ rightEnd.ext)

end R5Z.PhysBT
