import R5ZFeePackRanks
/-! §4.1 某列没有用到 q 的次行时，间隙不增加任何名次。其余公用列用同一个插号宽度。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {h : Addr} {x q d i j v m r n : ℕ}
local notation "μ" => push q d

def gapWidth (A B : Table) (q d x : ℕ) := if q ∈ pathOf A x then (pathGap B q d).length else 0

theorem path_plain (w : Window A B q d h) (s : Anchors A) (o : A.Ordered)
    (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x)
    (t : q ∉ pathOf A x) : pathOf B (x+d) = (pathOf A x).map (μ) := by
  rw [← path_move w p e s k l z]
  symm
  apply List.filter_eq_self.mpr
  intro i b
  apply decide_eq_true
  by_contra! y
  have g : Group (μ) q i := ⟨y.2.le.trans_eq (push_at q d).symm,
    fun ⦃j⦄ u => (push_left u).trans_lt (u.trans_le y.1)⟩
  have u := s.same w.same (p.trans_lt w.last.earlier)
  have a := (u.path_iff w.ord ((public_copy w p e k l).mpr z)).mp b
  have b' : B secondRow i (μ x) := by rw [push_right k.le];exact a.2
  have v : Round (μ) secondRow secondRow := by
    have v := Round.same (pushMono q d) second_valid
    rw [second_fixed p] at v;exact v
  exact t ((s.path_iff o z).mpr ⟨p,(w.slide.project (Nat.lt_succ_of_le l) k g v b').2⟩)

theorem lookup_move (w : Window A B q d h) (s : Anchors A) (o : A.Ordered)
    (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x)
    (v : i ∈ pathOf A x) : (pathOf B (x+d)).idxOf (μ i) =
      push (positionOf A q) (gapWidth A B q d x) ((pathOf A x).idxOf i) := by
  have m := List.mem_map_of_mem (f:=μ) v
  rw [← path_move w p e s k l z] at m
  have b0 := (List.mem_filter.mp m).1
  rw [name_index b0,name_index v,gapWidth]
  split
  next u => exact position_shift w p e s l u v
  next u =>
    have z := path_plain w s o p e k l z u
    rw [positionOf,← path_before b0,z,List.filter_map]
    have f : (fun a => decide (a < μ i)) ∘ (μ) = fun a => decide (a < i) := by
      funext a;simp only [Function.comp_apply,(pushMono q d).lt_iff_lt]
    rw [f,path_before v,List.length_map,positionOf]
    unfold push;split <;> rfl

theorem width_eq (w : Window A B q d h) (s : Anchors A) (o : A.Ordered)
    (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x) :
    positionOf B (x+d) = positionOf A x + gapWidth A B q d x := by
  rw [gapWidth]
  split
  next u => exact position_later w p e s k l z u
  next u => rw [positionOf,path_plain w s o p e k l z u,List.length_map];rfl
end
end R5Z.Fee
