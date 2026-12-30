import R5SeriesFigureWaveCofinal

/-! 不用展开即可构造迭代上确界、全部孩子和逐段共尾的严格新增样本。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Wave
open Fall (directBase)
open R5WReselectReview (Cut)
variable {K i m n : ℕ}

def base (K i m : ℕ) := Nest.Floor.many (directBase K i) m

def start (K i m : ℕ) := pack (3+i+m) (2+i) (base K i m) (unit K)

def direct (K i m n k : ℕ) := Fall.sample K (row (start K i m) (n+1)) k

theorem roof (K i m : ℕ) : Roof K (3+i+m) (2+i) (base K i m) := by
  rw [base,Fall.directBase_eq]
  obtain ⟨a,w⟩ := Nest.base_last K i
  cases m with
  | zero =>
    rw [Nat.add_zero,Nest.Floor.many_zero,show 2+i=3+i-1 by omega]
    exact (old_roof a w.good.tier.1).1
  | succ m =>
    obtain ⟨_,_,e⟩ := All.many_last w.good a.len m
    exact ⟨(Nest.Floor.repeats w _).2,by omega,by omega,
      by rw [show 3+i+(m+1)=3+i+m+1 by omega,e,a.mark,show 3+i-1=2+i by omega]⟩

theorem examples (K i m n : ℕ) :
    let s := start K i m
    Added (peak s) ∧ Added (row s (n+2)) ∧
      next (peak s) n = row s (n+1) ∧ Success (row s (n+1)) ∧
      (∀ k, Added (direct K i m n k)) ∧ StrictMono (fun k => (direct K i m n k).2) ∧
      ∀ w : Cut, w.val.val < (row s (n+2)).2 → ∃ k, w.val.val < (direct K i m n k).2 := by
  have a := roof K i m
  have g : 0 < 2+i := by omega
  have d : Shape K true (unit K) := .base (.one _)
  have l := a.lower g
  exact ⟨added_peak a g d l,added_row a g d l _,children (Fall.marked a g d.short l) n,
    (Shape.row a g d l (n+1)).pair,series a g d l n⟩

end R5Series.Figure.Gate.Wave
