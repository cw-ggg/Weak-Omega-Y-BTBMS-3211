import R5ZHZYMountainArray
import OneY.PairPTO.Power
/-! 所有整数种子和 139 的初始父图与普通原生取样。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZHZYMountain
open R5ZFullPairRank
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO.Native

variable {k t j n i r p v : ℕ} {B : Cut}

theorem power_layer (l : v < length (power n t)) (a : Edge (power n t) i r v p) : i < n := by
  have h : Bad (ZeroY.Expr.seed (n+1)) ⟨n,0,0⟩ := seed_root n
  obtain ⟨y,b,u,q,tag,old,_⟩ := trace h (n:=t) l a
  have lt := ((graph _ i).row u).parent_left old
  change y < 1 ∧ b ≤ t ∨ y = 1 ∧ b < t ∧ (i < n ∨ i = n ∧ u < 0) at tag
  omega

theorem power_cover (h : B.val.val = array k t n) (len : n ≤ t+1) :
    Cover (k+1) (power (k+2) n) B := by
  refine ⟨Nat.succ_pos _,array_shape h,(array_size h).trans (power_length _ _).symm,?_⟩
  intro i r v p w a
  have lev := power_layer w a
  have left := ((graph _ i).row r).parent_left a
  have height := (graph _ i).parent_source a
  change v < (power (k+2) n).values.length at w
  rw [power_length] at w
  have ht : (graph (power (k+2) n) i).height v = v := power_height lev (by omega : v ≤ n)
  rw [ht] at height
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have orig : Edge (power (k+2) n) i r (j+1) j := power_parent lev (by omega) (by omega)
  obtain rfl : p = j := Option.some.inj (a.symm.trans orig)
  exact ⟨by omega,array_pay h (by omega) (by omega) (by omega) _⟩

theorem bare_layer (l : v < length (Copy.t false n)) (a : Edge (Copy.t false n) i r v p) : i ≤ 1 := by
  have h : Bad (Copy.w false) ⟨1,1,1⟩ := Copy.root false
  obtain ⟨y,b,u,q,tag,old,_⟩ := trace h (n:=n) l a
  change y < 2 ∧ b ≤ n ∨ y = 2 ∧ b < n ∧ (i < 1 ∨ i = 1 ∧ u < 1) at tag
  by_contra! hi
  have lt := ((graph _ i).row u).parent_left old
  obtain rfl : y = 1 := by omega
  let A := base (Copy.w false)
  have top : (layers A 2).row.value 1 = 1 := by decide +kernel
  have le := layers_value_antitone A (show 2 ≤ i from hi) 1
  have g := (layers A i).positive 1
  have nop := (layers A i).row.parent_none_of_one (show (layers A i).row.value 1 = 1 by omega)
  have zero : (graph (Copy.w false) i).height 1 ≤ 0 :=
    ((graph (Copy.w false) i).parent_none_iff 0 1).mp nop
  have := (graph _ i).parent_source old
  omega
theorem bare_cover (h : B.val.val = array 0 0 (n+1)) : Cover 1 (Copy.t false n) B := by
  refine ⟨Nat.succ_pos _,array_shape h,(array_size h).trans (Copy.size _ _).symm,?_⟩
  intro i r v p w a
  have lev := bare_layer w a
  have left := ((graph _ i).row r).parent_left a
  have height := (graph _ i).parent_source a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have l : j < n+1 := by unfold length at w;rw [Copy.size] at w;omega
  suffices Edge (Copy.t false n) i r (j+1) j ∧ (i = 1 → r ≤ 0) by
    obtain rfl : p = j := Option.some.inj (a.symm.trans this.1)
    exact ⟨lev,array_pay h l lev this.2 _⟩
  rcases lev.eq_or_lt with rfl|lo
  · have hh : (graph (Copy.t false n) 1).height (j+1) = 1 := Copy.capHeight (Nat.succ_pos _) w
    rw [hh] at height
    obtain rfl : r = 0 := by omega
    exact ⟨Copy.capParent w,by omega⟩
  have ht : (graph (Copy.t false n) i).height (j+1) = j+1 := Copy.ht (p:=false) lo w
  rw [ht] at height
  exact ⟨Copy.parent (p:=false) lo w (by omega),by omega⟩
end R5ZHZYMountain
