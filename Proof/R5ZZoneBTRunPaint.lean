import R5ZZoneBTRunLink

/-! 整片装回后恰好取回原片；允许内部有多个空根。 -/
set_option maxHeartbeats 1600000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5Series.Figure.Gate (stripPort)

def Positive (v : Forest) := ∃ bs, v.cols = []::bs

def Good (vs : List Forest) := ∀ v ∈ vs, Positive v

variable {p r : ℕ} {cs ds : List Column} {a : Column}

theorem Exit.split (e : Exit p ds) : segment p ds = [] ∧ ds.dropWhile (stays p) = ds := by
  cases ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons c ds =>
    have t : stays p c = false := by
      cases c with
      | nil => rfl
      | cons u es => exact decide_eq_false (e u.1 rfl).not_ge
    simp [segment,t]

theorem split_segment (z : ∀ c ∈ cs, stays p c = true) (e : Exit p ds) :
    segment p (cs ++ ds) = cs ∧ (cs ++ ds).dropWhile (stays p) = ds := by
  induction cs with
  | nil => exact e.split
  | cons c cs ih =>
    obtain ⟨a,b⟩ := ih (List.forall_mem_cons.mp z).2
    rw [List.cons_append,segment,List.takeWhile_cons,List.dropWhile_cons,if_pos (z _ (.head _)),
      if_pos (z _ (.head _)),b];exact ⟨congrArg _ a,rfl⟩

theorem split_paint (l : p < r) (cs : List Column) (e : Exit p ds) :
    segment p (paintAll r p cs ++ ds) = paintAll r p cs ∧
    (paintAll r p cs ++ ds).dropWhile (stays p) = ds := by
  refine split_segment ?_ e
  intro a m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  cases c with
  | nil => exact decide_eq_true le_rfl
  | cons u t => rw [paint_cons];exact decide_eq_true (show p ≤ u.1+r by omega)

theorem unpaint (l : p < r) (cs : List Column) : R5ZBTZone.rename r p (paintAll r p cs) = .node cs := by
  have k : (paintAll r p cs).map (stripPort p) = (Tree.map (push r) (.node cs)).cols := by
    rw [ker_map_cols,Tree.cols,paintAll,List.map_map]
    apply List.map_congr_left
    intro a _
    change stripPort p (paint r p a) = _
    cases a with
    | nil => simp [paint_nil,bare,stripPort];rfl
    | cons u es =>
      have ne : paint r p (u::es) ≠ bare p := by
        rw [paint_cons];intro e
        have : u.1+r = p := congrArg Prod.fst (List.cons.inj e).1
        omega
      unfold bare at ne
      rw [stripPort,if_neg ne,paint_ne (by simp)]
  have ii : (·-r) ∘ push r = id := by funext i;simp [push,shiftVal]
  rw [R5ZBTZone.rename,k,show Tree.node (Tree.map (push r) (.node cs)).cols = Tree.map (push r) (.node cs) by rfl,
    treeMap_map,ii,treeMap_id]

theorem unpaint_plain (l : p < r) (cs : List Column) :
    readLayer false r p (bare p :: paintAll r p cs) = plain (.node ([]::cs)) := by
  change plain (R5ZBTZone.rename r p (paintAll r p ([]::cs))) = _
  rw [unpaint l]

end R5ZZoneBTRun
