import R5ZFeePositiveGrid
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A : Table}
namespace Sample
open Cert
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
variable {p : Bool} (b : A.bit = Cert.bit (grid p)) (o : A.Ordered) (l : A.n = 5+width p)
  (r : ∀ j < 5+width p, records A j = symbol (grid p) j)
include b

theorem link : A.Return 3 (3+width p) := by
  have t : ret (grid p) 3 (3+width p) := by cases p <;> decide +kernel
  intro g x l
  rw [b];unfold Cert.bit
  rw [ret,List.all_eq_true] at t
  exact ⟨fun a => (of_decide_eq_true (t (g,x) (List.mem_append.mpr (.inl a))) l).mp a,
    fun a => (of_decide_eq_true (t (g,x) (List.mem_append.mpr (.inr a))) l).mpr a⟩

theorem top : SlotMax A (3+width p) 3 publicRow := by
  constructor
  · rw [b,Cert.bit];cases p <;> decide +kernel
  have e : ∀ a ∈ grid p (3+width p), a.2 = 3 → a.1 ≤ publicRow := by cases p <;> decide +kernel
  intro g y;rw [b] at y;exact e (g,3) y rfl

theorem last : LastPaid A 3 2 highRow := by
  have e : ∀ a ∈ grid p 3, a.1 ≤ highRow := by cases p <;> decide +kernel
  refine ⟨⟨by rw [col,b,Cert.bit];cases p <;> decide +kernel,fun ⦃_⦄ y => Nat.lt_succ_iff.mp (Table.lt y)⟩,?_⟩
  intro i h v;rw [b] at v;exact e (h,i) v

theorem pub : A publicRow 2 3 := by rw [b,Cert.bit];cases p <;> decide +kernel

theorem miss : ¬ A highRow 3 (3+width p) := by rw [b,Cert.bit];cases p <;> decide +kernel

theorem peak : PeakLate A 3 (3+width p) 3 publicRow := by
  have e : ∀ a ∈ grid p (3+width p), 3 ≤ a.2 → a.2 = 3 ∧ a.1 ≤ publicRow := by cases p <;> decide +kernel
  refine ⟨le_rfl,⟨(top b).bit,?_⟩,?_⟩
  · intro i v
    rcases lt_or_ge i 3 with k|k
    · exact k.le
    rw [b] at v;exact (e (publicRow,i) v k).1.le
  intro i h k v;rw [b] at v;exact (e (h,i) v k).2

include o l r

theorem first : FirstFrom A 2 3 (width p) 4 := by
  have wd : 0 < width p := by cases p <;> decide
  refine ⟨by decide,?_,?_,?_,?_⟩
  · refine (over_iff o (link b) wd).mpr ⟨by decide,by omega,by intros;omega,?_⟩
    rw [r _ (by omega),r _ (by omega)];cases p <;> decide +kernel
  · intro x d k a t
    by_contra! e
    exact allowed b o l a (t.change ((take_same _ _).restrict e))
  · intro x d k a t y
    have v := t.width
    cases p with
    | false => exact v
    | true =>
      change k+d = 4+2 at y
      change 2 ≤ d
      by_contra! short
      obtain rfl : d = 1 := by omega
      obtain rfl : k = 5 := by omega
      have j := t.start
      obtain ⟨_,_,pre,fail⟩ := (over_iff o (over_root t).1 v).mp t
      rcases (show x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl|rfl|rfl
      · have k := pre 3 (by decide) (by decide)
        rw [r _ (by decide),r _ (by decide)] at k
        exact absurd k (by decide +kernel)
      · have k := pre 4 (by decide) (by decide)
        rw [r _ (by decide),r _ (by decide)] at k
        exact absurd k (by decide +kernel)
      have k := (over_root t).1 (h:=Cert.single 3 0) (by decide : 3 < 4)
      simp only [col,b,Cert.bit] at k
      exact absurd k (by decide +kernel)
  intro x t;have := t.start;omega
end Sample
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
