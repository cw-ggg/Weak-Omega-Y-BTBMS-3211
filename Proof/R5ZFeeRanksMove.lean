import R5ZFeeRank
/-! 原生表父号压到实际次行名次。付款父的移号由两条名表决定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {h : Addr} {x q d i j v m r n : ℕ}
    {α β : Type} {f : α → β} {D : List (Slot α)} {T : List (Slot β)}
local notation "μ" => push q d
local notation "π" => push (positionOf A q) (List.length (pathGap B q d))

theorem path_added (w : Window A B q d h) (s : Anchors A) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (z : A publicRow 2 x) (u : q ∈ pathOf A x) (l : x ≤ q+d) :
    (pathOf B (x+d)).map (positionOf B) = List.range (positionOf A x + (pathGap B q d).length) := by
  rw [← position_later w p e s (path_mem.mp u).1 l z u,positionOf]
  apply List.ext_getElem
  · simp
  intro i y k
  rw [List.getElem_map,List.getElem_range,← name_index (List.getElem_mem _)]
  exact (path_sorted _ _).nodup.idxOf_getElem _ _

theorem path_gap_pos (w : Window A B q d h) (s : Anchors A) (p : 2 ≤ q)
    (v : publicAt A q) (e : publicRow ≤ h) : 0 < (pathGap B q d).length := by
  have b : B publicRow 2 (q+d) := by
    rcases v with rfl|v
    · exact public_anchor w e
    exact Table.trans ((w.same w.last.earlier).mp v) w.top.bit e
  have y := s.same w.same (p.trans_lt w.last.earlier)
  have t := (y.supplied w.ord b w.top.bit (public_lt.trans_le e)).2
  exact List.length_pos_of_mem (a:=q) (List.mem_filter.mpr ⟨t,decide_eq_true le_rfl⟩)

def indexed (A : Table) (x : ℕ) (a : Slot α) : Slot α :=
  mark ((pathOf A x).idxOf (ofLex a).1) (ofLex a).2

theorem indexed_move (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (s : Anchors A) (l : x ≤ q+d) (z : A publicRow 2 x) (u : q ∈ pathOf A x)
    (source : Named A x x D) (t : T = D.map (shift q d f)) :
    T.map (indexed B (x+d)) = (D.map (indexed A x)).map
      (shift (positionOf A q) (pathGap B q d).length f) := by
  rw [t,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a y
  have a0 := (source _ y).2
  have b0 : μ (ofLex a).1 ∈ pathOf B (x+d) := by
    have b := List.mem_map_of_mem (f:=μ) a0
    rw [← path_move w p e s (path_mem.mp u).1 l z] at b
    exact (List.mem_filter.mp b).1
  change mark ((pathOf B (x+d)).idxOf (μ (ofLex a).1)) _ = mark (π ((pathOf A x).idxOf (ofLex a).1)) _
  rw [name_index b0,name_index a0,position_shift w p e s l u a0]
  rfl
end
end R5Z.Fee
