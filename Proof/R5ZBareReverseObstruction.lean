import R5ZBareReverseLocal
import R5ZCantorLiftTowerExact
/-! 整数点保证存在两层起始表。唯一尚需排除的局部图形是同一上层列的两个行根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareReverse
open R5ZHZYBare (Q middle)
open R5ZFullPairRank (dst target)
open R5ZYLiftPosition (point)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OneY.Normalization OneY.Normalization.Table
noncomputable section
variable {n : ℕ} {A : Table}

def Two (A : Table) := ∀ ⦃k q i j⦄, A k q i j → k ≤ 1
def Fork (A : Table) := ∃ q r j, q < r ∧ A 1 q q j ∧ A 1 r r j

theorem fork_iff (h : Two A) : Fork A ↔ OmegaY.PTO.rho (point false) ≤ A.rho := by
  constructor
  · rintro ⟨_,_,_,l,a,b⟩;rw [←nine_rank];exact (triangle a b l).le
  intro l
  by_contra u
  refine l.not_gt (single_iff.mp ⟨fun _ _ _ _ _ a => h a,?_⟩)
  intro q r i v j _ e f
  rcases lt_trichotomy q r with p|p|p
  · exact (u ⟨q,r,j,p,Table.root e,Table.root f⟩).elim
  · exact p
  exact (u ⟨r,q,j,p,Table.root f,Table.root e⟩).elim

theorem slot_upper (n : ℕ) : R (slot n) < R (dst 0 false) :=
  (ext_iff.mp (inside_power n 1)).2.trans ((upper n).trans ((R5ZHZYBare.right n).trans
    (R5PointAnchor.smaller (R5ZFullPairRank.live 0 false).ne _)))

theorem integer : R (dst 0 true) = rank (ZeroY.Expr.seed 3) := by
  have h := (R5ZFullPairRank.eq_iff (s:=point true) (w:=[1,3,10])
    (R5ZYLiftPosition.point_word true) (R5ZFullPairRank.raw 0 true)).mp
      R5Z.Cantor.Queries.LiftRun.Tower.ten
  exact h.symm.trans (R5ZFullPairRank.hzy true).symm

/-- 使用整数点存在定理得到的抽象轨迹，只用于给出两层表，不能保证单根。 -/
def reference (n : ℕ) : Track n where
  holds x D z := z = R5ZHZYBare.A n ∧ ∃ s : ZeroY.Expr, code s = D ∧ rank s = R x
  small := by
    rintro x D _ ⟨rfl,_⟩
    rw [←R5ZHZYBare.rawQ,←R5TriProbe.compare];exact R5ZHZYBare.left n
  step := by
    rintro x _ _ h ⟨rfl,s,rfl,e⟩ k _
    have l : R (R5PointAnchor.child x k) < rank s := by
      rw [e];apply R5PointAnchor.smaller
      intro t
      have b := (R5ZHZYBare.left n).trans_le (ext_iff.mp h).1
      rw [R5PointAnchor.rank_nil t] at b;exact b.not_ge bot_le
    obtain ⟨t,p,g⟩ := rank_interval s _ l.le
    refine ⟨code t,_,⟨rfl,t,rfl,g⟩,.inl ⟨code t,?_,.inl (Into.refl _)⟩⟩
    rcases p.eq_or_strictDescent with rfl|d
    · exact (l.ne g.symm).elim
    clear l e p
    induction d with
    | single a => exact .single (step_table a)
    | tail _ a ih => exact .tail ih (step_table a)

theorem available (n : ℕ) : ∃ s : ZeroY.Expr, OneY.Numeric.Generated s ∧ Two (code s) ∧
    (code s).rho = R (slot n) ∧ (reference n).holds (slot n) (code s) (R5ZHZYBare.A n) := by
  have l := (slot_upper n).trans ((R5ZFullPairRank.between 0).2.1.trans_eq integer)
  obtain ⟨s,p,e⟩ := rank_interval _ _ l.le
  have b := (Table.code_rank s).trans e
  have g : OneY.Numeric.Generated s := ⟨3,p⟩
  exact ⟨s,g,fun _ _ _ _ a => Nat.le_of_lt_succ
    ((R5ZFullPairRank.Height.below (n:=2)).mp (b.trans_lt l) a),b,rfl,s,rfl,e⟩
end
end R5ZBareReverse
