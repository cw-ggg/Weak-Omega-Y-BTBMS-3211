import R5ZFeePositiveMatching
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
/-- 相邻等根的两棵底树只在共同长度内逐位查格。 -/
def Overlap (A : Table) (x d : ℕ) := ∀ ⦃i⦄, x ≤ i → i < endpoint A x → i+d < endpoint A (x+d) →
    A publicRow 2 i ∧ A publicRow 2 (i+d) ∧
    (depth A i = depth A (i+d) → publicTag A i = publicTag A (i+d) → MatchedRows A i (i+d))

def Pairs (A : Table) := ∀ ⦃x d⦄, 2 ≤ x → 0 < d → x+d < A.n → endpoint A x = x+d →
    col A x = col A (x+d) → Overlap A x d

theorem rises_here (s : Anchors A) (o : A.Ordered) (p : Overlap A x d) (z : 2 < x)
    (e : col A x = col A (x+d)) (b : A.BelowCol (x+d) (i+d)) (h : A.Over x d i) :
    tape A (leaf original A) x < tape A (leaf original A) (x+d) := by
  have a := h.start
  have y := ((block o (over_root h).2).span _).mp b
  have m (x : ℕ) : (tape A (leaf original A) x).length = endpoint A x-x := by simp [tape]
  have m0 := m x
  have m1 := m (x+d)
  have j0 (k : ℕ) (u : k < (tape A (leaf original A) x).length) (v : x+k < i) :
      (tape A (leaf original A) x)[k] = (tape A (leaf original A) (x+d))[k]'(by omega) := by
    rw [tape_at,tape_at,show x+d+k=x+k+d by omega]
    obtain ⟨l,r,t⟩ := p (i:=x+k) (by omega) (by omega) (by omega)
    have b0 := stamp_move (retain_of_exit h.prior (vacant e)) z v
    rw [push_right (Nat.le_add_right _ _)] at b0
    exact (matching s o l r t original).2.mp b0.symm
  rw [List.lt_iff_exists]
  by_cases u : i < endpoint A x
  · refine .inr ⟨i-x,by omega,by omega,fun k h => j0 k (by omega) (by omega),?_⟩
    rw [tape_at,tape_at,show x+(i-x)=i by omega,show x+d+(i-x)=i+d by omega]
    obtain ⟨l,r,t⟩ := p a.le u y.2
    exact (matching s o l r t original).1.mp (over_stamp s o z e h l r).2
  refine .inl ⟨?_,by omega⟩
  apply List.ext_getElem (by rw [List.length_take];omega)
  intro k t _
  rw [List.getElem_take];exact j0 k t (by omega)

def EqualSorted (A : Table) := ∀ ⦃x y m⦄, 2 ≤ m → OY.Direct A m x → OY.Direct A m y →
  endpoint A x = y → col A x = col A y → ∃ strict, Compare A [y] [x] strict

theorem adjacent_order (s : Anchors A) (o : A.Ordered) (p : Pairs A) (a : EqualSorted A) : TreeOrder A := by
  obtain ⟨w,rfl⟩ := o.represent
  by_contra c
  obtain ⟨x,d,i,b,u,e,y,h⟩ := adjacent c
  have l := (over_root h).2
  have v := h.width
  have k := p b v l u e
  obtain ⟨z,_,_⟩ := k (le_refl x) (by omega) (block o l).nonempty
  obtain ⟨m,r,t⟩ := parts s o z
  have f := ground_direct (names s o z t).1
  have g : OY.Direct (code w) m (x+d) := ground_direct (by rw [←e];exact (names s o z t).1)
  have m0 := f.2 ⟨_,z⟩
  obtain ⟨strict,comp⟩ := a m0 f g u e
  have q := Mixed.compare o (m:=m) (n:=m) ⟨m0,by simpa using g⟩ ⟨m0,by simpa using f⟩ rfl comp
  simp only [forest,List.flatMap_singleton] at q
  have lt := rises_here s o k (Table.lt z) e y h
  cases strict
  · exact lt.ne' q
  exact lt.not_gt q

theorem local_order (s : Anchors A) (o : A.Ordered) (p : Pairs A) (a : Sorted A) : TreeOrder A :=
  adjacent_order s o p (fun ⦃_ _ _⦄ l u v e _ => a l u v e)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
