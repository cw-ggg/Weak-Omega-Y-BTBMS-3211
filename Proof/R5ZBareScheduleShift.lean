import R5ZBareClock
/-! 底层分数加二，上层只对不同列保持原分数。各区间的左端列给本段每个位置付两行。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock
variable {c n x y u v k j : ℕ} {D E : Scores}

def fee (k j : ℕ) := if k = 0 then j+2 else j

structure Shift (E : Scores) (c n : ℕ) (D : Scores) : Prop where
  guard : ∀ ⦃y⦄, c ≤ y → y ≤ c+n → E 0 c y = 2
  low : ∀ ⦃x y⦄, x ≤ y → y < n → E 0 (c+1+x) (c+1+y) = D 0 x y + 2
  high : ∀ ⦃x y⦄, x < y → y < n → E 1 (c+1+x) (c+1+y) = D 1 x y

theorem opening (n : ℕ) : Shift first 1 n first := by
  constructor
  · intros;rfl
  · intros; simp [first];omega
  intro x y xy _;simp [first,xy.ne]

namespace Shift
variable (a : Shift E c n D)
include a

theorem height (l : c ≤ x) (b : x ≤ c+n) : 2 ≤ E 0 x x := by
  rcases l.eq_or_lt with rfl|p
  · exact (a.guard le_rfl b).ge
  obtain ⟨z,rfl⟩ : ∃ z, x = c+1+z := ⟨x-(c+1),by omega⟩
  rw [a.low le_rfl (by omega)];omega

theorem pay (uv : u < v) (vn : v < n) (hk : k < 2) (p : j+1 ≤ D k u v) :
    fee k j + 1 ≤ E k (c+1+u) (c+1+v) := by
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · rw [a.low uv.le vn];simp [fee];omega
  rw [a.high uv vn];exact p

theorem raised (vn : v < n) (ux : u ≤ x) (xy : x ≤ y) (yn : y < n) :
    Score.updated (E 0) (c+1+u) (c+1+v) k 0 (c+1+x) (c+1+y) =
      Score.updated (D 0) u v k 0 x y + 2 := by
  have xn := xy.trans_lt yn
  have un := ux.trans_lt xn
  have h := a.low le_rfl un
  have h' := a.low le_rfl vn
  have := a.low ux xn
  have := a.low xy yn
  unfold Score.updated Score.branch
  split <;> split <;> omega

theorem copy (uv : u < v) (vn : v < n) (hk : k < 2) (pj : k = 1 → j = 0) :
    Shift (Scores.copy E (c+1+u) (c+1+v) k (fee k j)) c (n+(v-u)) (Scores.copy D u v k j) := by
  have sub : c+1+v-(c+1+u) = v-u := by omega
  have cut : ∀ y, v ≤ y → c+1+y-(v-u) = c+1+(y-(v-u)) := by intros;omega
  constructor
  · intro y l b
    simp only [Scores.copy,Score.copy,sub,if_pos (by omega : c < c+1+u)]
    split <;> exact a.guard (by omega) (by omega)
  · intro x y xy yn
    simp only [Scores.copy,Score.copy,Nat.add_lt_add_iff_left,sub]
    split
    · exact a.low xy (by omega)
    rw [cut y (by omega)]
    split
    · exact a.low (by omega) (by omega)
    split
    · have r := a.raised (k:=k) vn le_rfl (by omega : u ≤ y-(v-u)) (by omega)
      simp only [Score.seam,Score.cap,a.low le_rfl vn,a.low (by omega : x ≤ v) vn,r,fee]
      split_ifs <;> omega
    rw [cut x (by omega)]
    exact a.raised vn (by omega) (by omega) (by omega)
  intro x y xy yn
  simp only [Scores.copy,Score.copy,Nat.add_lt_add_iff_left,sub]
  split
  · exact a.high xy (by omega)
  rw [cut y (by omega)]
  split
  · exact a.high (by omega) (by omega)
  split
  · rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · simp [Score.seam,Score.cap]
    simp [Score.seam,Score.cap,fee,pj rfl]
  rw [cut x (by omega),Score.updated_above (show k ≤ 1 by omega),
    Score.updated_above (show k ≤ 1 by omega)]
  exact a.high (by omega) (by omega)
end Shift
end R5ZBareSchedule
