import R5ZBareClockRound
import R5ZHZYBareGap
/-! 139 的真支作为同一几何回合关系的起始输入和模拟目标。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareClock
open OneY OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open R5ZFullPairRank.Copy
variable {n m x y r : ℕ} {D : Scores}

abbrev matrix (n : ℕ) := scores (word (t false n))
def seed (n : ℕ) := ((t false n).values.length,matrix n)

theorem low_path (l : x < y) (b : y < (t false n).values.length) (h : r ≤ x) :
    ((level (word (t false n)) 0).row r).Ancestor x y := by
  induction l with
  | refl => exact .direct (parent (p:=false) (i:=0) (by decide) b h)
  | @step y l ih =>
    exact .step (ih (Nat.lt_trans (Nat.lt_succ_self y) b))
      (parent (p:=false) (i:=0) (by decide) b (h.trans (Nat.le_of_lt l)))

theorem low_score (l : x ≤ y) (b : y < (t false n).values.length) :
    matrix n 0 x y = x+1 := by
  let M := level (word (t false n)) 0
  have diag : score M x x = x+1 := by
    rw [score_diag];exact congrArg Nat.succ (ht (p:=false) (i:=0) (by decide) (l.trans_lt b))
  rcases l.eq_or_lt with rfl|h
  · exact diag
  exact le_antisymm (((score_valid M _).bound h b).trans_eq diag)
    ((score_iff M h.ne).mpr (low_path h b le_rfl))

theorem high_path (l : x < y) (b : y < (t false n).values.length) :
    ((level (word (t false n)) 1).row 0).Ancestor x y := by
  induction l with
  | refl => exact .direct (capParent b)
  | @step y l ih => exact .step (ih (Nat.lt_trans (Nat.lt_succ_self y) b)) (capParent b)

theorem high_score (l : x < y) (b : y < (t false n).values.length) :
    matrix n 1 x y = 1 := by
  let M := level (word (t false n)) 1
  have d : M.height y = 1 := capHeight (Nat.zero_lt_of_lt l) b
  have h := (score_valid M _).strict l b
  rw [score_diag,d] at h
  exact le_antisymm (Nat.le_of_lt_succ h) ((score_iff M l.ne).mpr (high_path l b))

def Flat (m : ℕ) (D : Scores) :=
  (∀ ⦃x y⦄, x ≤ y → y < m → D 0 x y = x+1) ∧ (∀ ⦃x y⦄, x < y → y < m → D 1 x y ≤ 1)

theorem flat (n : ℕ) : Flat (seed n).1 (seed n).2 :=
  ⟨fun _ _ l b => low_score l b,fun _ _ l b => (high_score l b).le⟩

abbrev width (m : ℕ) := 2*m+1
abbrev cols (i : ℕ) := 2+2*i

theorem live (h : Flat m D) : Live 1 2 m D cols (t false (width m)) ∧
    Top m D cols (t false (width m)) := by
  have len := size false (width m)
  have inside (i) (hi : i < m) : cols i + 1 < (t false (width m)).values.length - 1 := by
    unfold cols width at *; omega
  have sc : Scale.Models 2 1 m D (matrix (width m)) cols := by
    refine ⟨by unfold cols;intros;omega,?_,?_⟩
    · intro i x hi hx
      obtain rfl : i = 0 := by omega
      rw [low_score le_rfl (by have := inside x hx;omega),h.1 le_rfl hx]
      rfl
    intro i x y hi xy hy
    obtain rfl : i = 0 := by omega
    rw [low_score (by unfold cols;omega) (by have := inside y hy;omega),h.1 xy hy]
    exact Scale.Reads.exact (Nat.zero_lt_succ _) rfl
  refine ⟨⟨sc,fun h => inside _ h,?_,?_,?_,by unfold cols;intros;omega⟩,?_⟩
  · intro i hi
    exact parent (p:=false) (i:=0) (r:=0) (by decide) (by have := inside i hi;omega) (Nat.zero_le _)
  · intro i hi
    have z := ht (p:=false) (i:=0) (n:=width m) (x:=cols i + 1) (by decide)
      (by have := inside i hi;omega)
    exact (show 2 ≤ cols i + 1 by unfold cols;omega).trans_eq z.symm
  · intro i hi
    exact low_path (r:=0) (inside i hi) (by omega) (Nat.zero_le _)
  intro x y xy hy
  exact ⟨h.2 xy hy,fun _ => Nat.zero_lt_one.trans_eq
    (high_score (sc.increasing xy hy) (by have := inside y hy;omega)).symm⟩

theorem opening (h : Flat (m+1) D) :
    ∃ v, StrictDescent v (t false (width (m+1))) ∧ Port 1 2 m D cols v ∧ Top m D cols v := by
  obtain ⟨a,b⟩ := live h
  obtain ⟨v,_,d,p⟩ := shrink a b (Nat.lt_succ_self m)
  exact ⟨v,d,p⟩
end R5ZBareClock
