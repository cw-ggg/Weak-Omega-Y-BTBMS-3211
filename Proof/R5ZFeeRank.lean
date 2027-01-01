import R5ZFeeSecondChain
/-! 次行名次的实际增量为间隙内的有效父个数。旧名早于根时不增加。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {h : Addr} {x q d i j v m r n : ℕ}
local notation "μ" => push q d

def pathGap (B : Table) (q d : ℕ) := (pathOf B (q+d)).filter (fun i => decide (q ≤ i))

theorem position_old (s : A.Same B n) (l : i < n) : positionOf B i = positionOf A i := by
  have k : pathOf B i = pathOf A i := by
    apply List.Pairwise.eq_of_mem_iff (path_sorted _ _) (path_sorted _ _)
    intro j
    rw [path_mem,path_mem]
    refine and_congr_right fun t => ?_
    rw [enabled,enabled,s (t.trans l),s l]
  rw [positionOf,positionOf,k]

theorem path_count (L : List ℕ) (q d : ℕ) :
    L.length = (L.filter (fun i => decide (i < q ∨ q+d ≤ i))).length +
      (L.filter (fun i => decide (q ≤ i ∧ i < q+d))).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.length_cons,List.filter_cons]
    split <;> split <;> simp_all only [decide_eq_true_eq,not_and, List.length_cons] <;> omega

theorem inside_count (v : q+d ∈ pathOf B j) :
    (pathOf B j).filter (fun i => decide (q ≤ i ∧ i < q+d)) = pathGap B q d := by
  rw [pathGap,← path_before v,List.filter_filter]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp

theorem position_later (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (s : Anchors A) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x) (u : q ∈ pathOf A x) :
    positionOf B (x+d) = positionOf A x + (pathGap B q d).length := by
  have m := path_move w p e s k l z
  have b : q+d ∈ pathOf B (x+d) := by
    have y := List.mem_map_of_mem (f:=μ) u
    rw [← m,push_at] at y;exact (List.mem_filter.mp y).1
  rw [positionOf,path_count _ q d,m,List.length_map,inside_count b];rfl

theorem position_root (w : Window A B q d h) :
    positionOf B (q+d) = positionOf A q + (pathGap B q d).length := by
  have s : (pathOf B (q+d)).filter (fun i => decide (i < q ∨ q+d ≤ i)) = pathOf B q := by
    apply List.Pairwise.eq_of_mem_iff ((path_sorted _ _).filter _) (path_sorted _ _)
    intro i
    rw [List.mem_filter,path_mem,path_mem,decide_eq_true_eq]
    have y (l : i < q) : enabled B (q+d) i ↔ enabled B q i := by
      exact or_congr_right (and_congr_right fun _ => w.last.eq l)
    exact ⟨fun u => by
      have l := u.2.resolve_right u.1.1.not_ge
      exact ⟨l,(y l).mp u.1.2⟩,fun v => ⟨⟨v.1.trans w.last.earlier,(y v.1).mpr v.2⟩,.inl v.1⟩⟩
  have t : (pathOf B (q+d)).filter (fun i => decide (q ≤ i ∧ i < q+d)) = pathGap B q d := by
    apply List.filter_congr
    intro i y
    simp only [(path_mem.mp y).1,and_true]
  rw [← position_old w.same w.last.earlier,positionOf,path_count _ q d,s,t];rfl

theorem rank_inside (u : q ∈ pathOf A x) (l : i < q) (y : i ∈ pathOf A x) : i ∈ pathOf A q := by
  rw [← path_before u];exact List.mem_filter.mpr ⟨y,decide_eq_true l⟩

theorem position_shift (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (s : Anchors A) (l : x ≤ q+d) (u : q ∈ pathOf A x)
    (y : i ∈ pathOf A x) : positionOf B (μ i) = push (positionOf A q) (pathGap B q d).length (positionOf A i) := by
  rcases lt_trichotomy i q with t|rfl|t
  · rw [push_left t,position_old w.same (t.trans w.last.earlier),push_left (name_strict (rank_inside u t y))]
  · rw [push_at,push_at];exact position_root w
  have m := rank_inside y t u
  have a := (path_mem.mp y).2.resolve_left (by omega)
  rw [push_right t.le,push_right (name_strict m).le]
  exact position_later w p e s t ((path_mem.mp y).1.le.trans l) a.1 m
end
end R5Z.Fee
