import R5ZBareReverseBound
/-! 上层出现两个行根时，原始 139 表已可按三列直接嵌入。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZBareReverse
open OneY.Normalization OneY.Normalization.Table
open R5ZFullPairRank.Copy (w)
open R5ZYLiftPosition (point)
variable {A : Table} {x y i j k q r : ℕ}

theorem nine_rank : (code (w false)).rho = OmegaY.PTO.rho (point false) := by
  have e : (R5ZFullPairRank.sourceOne false).val = w false := ZeroY.Expr.ext R5ZYLiftPosition.second.1
  rw [code_rank,←e];exact R5ZFullPairRank.hzy false

theorem nine_layer (e : code (w false) k q i j) : k ≤ 1 := by
  have u : j < 3 := Table.bound e
  have v := Table.lt e
  have t : i = 0 ∧ j = 1 ∨ j = 2 := by omega
  rcases t with ⟨rfl,rfl⟩|rfl
  · have h : (code (w false)).take 2 = grid 0 := by
      rw [←code_take];apply congrArg code;apply ZeroY.Expr.ext
      exact (OneY.Numeric.expandValues_zero (w false).values (w false).legal).symm
    have f : (code (w false)).take 2 k q 0 1 := ⟨by decide,e⟩
    rw [h] at f;exact (grid_single 0).height (Table.bound f) f
  have p : Bad (w false) ⟨1,1,1⟩ := R5ZFullPairRank.Copy.root false
  exact (p.peak.high e).1

theorem triangle (a : A 1 x x j) (b : A 1 y y j) (l : x < y) :
    Into (code (w false)) A := by
  have m := Table.lt b
  have t := Table.bound b
  let f := fun n : ℕ => if n = 0 then x else if n = 1 then y else j
  have z : (code (w false)).n = 3 := rfl
  refine ⟨f,?_,?_,?_⟩
  · intro i _;unfold f;split_ifs <;> omega
  · intro i v h u;unfold f;split_ifs <;> omega
  intro k q i v u e
  have p := Table.prior a b l
  have s := nine_layer e
  have tri : A k x x y ∧ A k y y j ∧ A k x x j := by
    rcases s.eq_or_lt with rfl|g
    · exact ⟨p,b,a⟩
    exact ⟨Table.layer p g,Table.layer b g,Table.layer a g⟩
  have := Table.le e
  have := Table.lt e
  have cases' : (q = 0 ∧ i = 0 ∧ v = 1) ∨ (q = 0 ∧ i = 0 ∧ v = 2) ∨
      (q = 0 ∧ i = 1 ∧ v = 2) ∨ (q = 1 ∧ i = 1 ∧ v = 2) := by omega
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact tri.1
  · exact tri.2.2
  · exact Table.refine tri.2.1 tri.1
  exact tri.2.1

theorem single_iff : Single A A.n ↔ A.rho < OmegaY.PTO.rho (point false) := by
  refine ⟨Single.lt,fun h => ⟨?_,?_⟩⟩
  · intro k q i j _ e
    have p : OmegaY.PTO.rho (point false) < OmegaY.PTO.rho (point true) := by
      rw [R5Global.less,R5ZYLiftPosition.point_word,R5ZYLiftPosition.point_word];decide
    rw [←R5ZFullPairRank.hzy true] at p
    exact le_of_not_gt fun l => (h.trans p).not_ge (R5ZFullPairRank.Height.dominant (n:=2) e l)
  intro q r i v j _ e f
  rw [←nine_rank] at h
  rcases lt_trichotomy q r with l|l|l
  · exact (h.not_ge (triangle (Table.root e) (Table.root f) l).le).elim
  · exact l
  exact (h.not_ge (triangle (Table.root f) (Table.root e) l).le).elim
end R5ZBareReverse
