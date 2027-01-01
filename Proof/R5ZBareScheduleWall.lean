import R5ZBareScheduleShift
/-! 段首左方来的边至多一行。一次付款不能修改后一段的底层高度。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock
variable {w c n u v k j : ℕ} {D E F : Scores}

def Wall (w : ℕ) (E : Scores) (c : ℕ) := ∀ ⦃x y⦄, x < c → c ≤ y → y < w → E 0 x y ≤ 1

structure Box (w : ℕ) (E : Scores) (c n : ℕ) (D : Scores) : Prop extends Shift E c n D where
  size : c+n < w
  wall : Wall w E c

theorem Wall.before (h : Wall w E c) (cu : c ≤ u) (uv : u < v) (vw : v < w) :
    Wall (w+(v-u)) (Scores.copy E u v k j) c := by
  intro x y l b t
  simp only [Scores.copy,Score.copy,if_pos (show x < u by omega)]
  split <;> exact h l (by omega) (by omega)

theorem Wall.after (h : Wall w E c) (uv : u < v) (vc : v < c) (ht : 2 ≤ E 0 u u) :
    Wall (w+(v-u)) (Scores.copy E u v k j) (c+(v-u)) := by
  intro x y l b t
  have uy := h (show u < c by omega) (by omega : c ≤ y-(v-u)) (by omega)
  simp only [Scores.copy,Score.copy,if_neg (by omega : ¬ y < v)]
  split
  · exact h (by omega) (by omega) (by omega)
  split
  · rw [Score.seam,Score.updated,if_neg (fun q => by have := q.2;omega)]
    exact (min_le_right _ _).trans uy
  have xy := h (show x-(v-u) < c by omega) (by omega : c ≤ y-(v-u)) (by omega)
  rw [Score.updated,if_neg (fun q => by have := q.2;omega)]
  exact xy

theorem Wall.divide (h : Wall w E c) (cv : c < v) :
    Wall (w+(v-c)) (Scores.copy E c v 0 1) v := by
  intro x y l b t
  simp only [Scores.copy,Score.copy,if_neg (by omega : ¬ y < v),if_pos l]
  split
  · exact h (by omega) (by omega) (by omega)
  exact (min_le_left _ _).trans (min_le_left _ _)

namespace Box
variable (a : Box w E c n D)
include a

theorem left (uv : u < v) (vw : v < w) (l : c+n < u) :
    Box (w+(v-u)) (Scores.copy E u v k j) c n D := by
  refine ⟨⟨?_,?_,?_⟩,by omega,a.wall.before (by omega) uv vw⟩
  · intro y cy b;rw [Scores.copy, Score.copy_internal (by omega)];exact a.guard cy b
  · intro x y xy b;rw [Scores.copy, Score.copy_internal (by omega)];exact a.low xy b
  intro x y xy b;rw [Scores.copy, Score.copy_internal (by omega)];exact a.high xy b

theorem right (uv : u < v) (l : v < c) (ht : 2 ≤ E 0 u u) (hk : k < 2) :
    Box (w+(v-u)) (Scores.copy E u v k j) (c+(v-u)) n D := by
  have cw := a.size
  have old (i x y : ℕ) (hi : i < 2) (cx : c ≤ x) (xy : x ≤ y) (yn : y ≤ c+n) :
      Scores.copy E u v k j i (x+(v-u)) (y+(v-u)) = E i x y := by
    rw [Scores.copy,←Price.old_of_ge (show u ≤ x by omega),←Price.old_of_ge (show u ≤ y by omega),
      Score.copy_old uv xy]
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · have h := a.wall (show u < c by omega) cx (by omega)
      rw [Score.updated,if_neg (fun q => by have := q.1.2.2;omega)]
    exact Score.updated_above (by omega)
  have move (x) : c+(v-u)+1+x = c+1+x+(v-u) := by omega
  refine ⟨⟨?_,?_,?_⟩,by omega,a.wall.after uv l ht⟩
  · intro y cy b
    obtain ⟨z,rfl⟩ : ∃ z, y = z+(v-u) := ⟨y-(v-u),by omega⟩
    rw [old 0 c z (by omega) le_rfl (by omega) (by omega)];exact a.guard (by omega) (by omega)
  · intro x y xy b;rw [move,move,old _ _ _ (by omega) (by omega) (by omega) (by omega)];exact a.low xy b
  intro x y xy b;rw [move,move,old _ _ _ (by omega) (by omega) (by omega) (by omega)];exact a.high xy b
end Box
end R5ZBareSchedule
