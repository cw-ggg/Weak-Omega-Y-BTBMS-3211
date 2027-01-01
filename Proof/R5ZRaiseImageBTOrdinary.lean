import R5ZRaiseImageBTJoint
import R5ZTreeSBNames
set_option maxHeartbeats 2200000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll moved movedCol value_eq)
open R5ZRaisedBT hiding outer
open R5ZTreeBT (packet)
variable {s t : Forward} {f : ℕ → ℕ} {p n r i : ℕ}
  {c : Column} {cs ds bs : List Column} {v d : Forest} {l : Layer} {b : Book} {w : List Forest}

/-- 只记录形状和普通尾的原生性，允许每段含多个单根。 -/
inductive Ordinary : ℕ → List Column → Prop where
  | nil {r : ℕ} : Ordinary r []
  | keep {r : ℕ} {c : Column} {cs : List Column} : port c = none → (∀ e ∈ c, Ordinary (r+1) e.2.cols) → Ordinary (r+1) cs →
      Ordinary r (c::cs)
  | gap {r p : ℕ} {v : Forest} {cs : List Column} : p < r → Native v → Positive v → Exit p cs → Ordinary (r+v.cols.length) cs →
      Ordinary r (paintAll r p v.cols ++ cs)

theorem ordinary_of_safe (a : Safe false s n cs) (u : ∀ v ∈ scan s.length cs, Native v) : Ordinary s.length cs := by
  induction a with
  | nil => exact .nil
  | @keep s n c cs g _ _ _ ir it =>
    rw [trigger_false] at g;rw [unfold_scan,R5ZBTZone.step,g] at u
    refine .keep g ?_ ?_
    · intro e m
      have h := ir e m;rw [List.length_append,List.length_singleton] at h
      exact h (fun _ k => u _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,m,k⟩)))
    rw [List.length_append,List.length_singleton] at it
    exact it (fun _ k => u _ (List.mem_append_right _ k))
  | @gap s n c cs p g k inv _ ih =>
    rw [trigger_false] at g;obtain rfl := port_iff.mp g
    rw [unfold_scan,R5ZBTZone.step,g] at u
    let y := value s.length p cs
    have pos : Positive y := by unfold y;rw [value_eq];exact ⟨_,rfl⟩
    change paintAll s.length p y.cols = bare p::segment p cs at inv
    have lp := congrArg List.length inv
    rw [paintAll,List.length_map,List.length_cons] at lp
    simp only [skip,List.length_append,List.length_replicate,List.length_cons] at ih
    rw [show s.length+((segment p cs).length+1) = s.length+1+(segment p cs).length by omega] at ih
    have t : Ordinary s.length (paintAll s.length p y.cols ++ cs.dropWhile (stays p)) :=
      .gap k.lt (u _ (.head _)) pos (exit_drop _ _) (by
        rw [lp,show s.length+((segment p cs).length+1) = s.length+1+(segment p cs).length by omega]
        exact ih (fun _ m => u _ (.tail _ m)))
    rw [inv,List.cons_append,segment,List.takeWhile_append_dropWhile] at t;exact t

theorem Ordinary.move (h : Ordinary r cs) (a : 0 < r) (i : ℕ) : Ordinary (r+i) (moved i cs) := by
  induction h with
  | nil => exact .nil
  | @keep r c cs g _ _ ir it =>
    refine .keep (by rw [R5ZTreeSB.port_moved,g];rfl) ?_ ?_
    · intro e m
      rw [movedCol,treeMapCol_eq_map] at m
      obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
      dsimp only;rw [ker_map_cols,show r+i+1 = r+1+i by omega]
      exact ir x k (by omega)
    rw [show r+i+1 = r+1+i by omega];exact it (by omega)
  | @gap r p v cs k j z e _ it =>
    change Ordinary _ (R5ZRenameBTFull.colsUp 1 i _)
    rw [R5ZRenameBTFull.colsUp,List.map_append,R5ZRenameBTFull.paint_up a]
    exact .gap (by unfold shiftVal;split <;> omega) j z (R5ZRenameBTFull.exit_up e 1 i)
      (by rw [show r+i+v.cols.length = r+v.cols.length+i by omega];exact it (by omega))
end R5ZRaiseImageBT
