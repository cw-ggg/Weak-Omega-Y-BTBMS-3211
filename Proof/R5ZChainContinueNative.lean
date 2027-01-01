import R5ZChainContinueStack

/-! 所有平移族中的上一支恰等于下一支在首宿主处的原生局部权。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open OmegaY.PTO (rho)
open Ordinal
variable {A T V : Table} {d n i j : ℕ} {s : List ℕ} {u v : State}

theorem RowStack.along (o : RowStack A d v.1 v.2) (q : Valid v.1 v.2)
    (p : Relation.ReflTransGen Step u v) :
    Reach d u.1 v.1 ∧ RowStack A d u.1 u.2 ∧ Valid u.1 u.2 := by
  induction p with
  | refl => exact ⟨.refl,o,q⟩
  | tail _ k ih =>
    obtain ⟨b,y⟩ := o.step k
    obtain ⟨g,h⟩ := ih y (move q k).1
    exact ⟨g.tail b,h⟩

theorem RowStack.of_reach (o : RowStack A d T s) (q : Valid T s) (p : Reach d V T) :
    ∃ r, Relation.ReflTransGen Step (V,r) (T,s) := by
  induction p generalizing s with
  | refl => exact ⟨_,.refl⟩
  | tail _ e ih =>
    obtain ⟨r,k⟩ := o.back q e
    obtain ⟨s',w⟩ := ih (o.step k).2 (move q k).1
    exact ⟨s',w.tail k⟩

theorem init (n i : ℕ) : RowStack (Blocks.B n 0) (7+n*3) (Blocks.B n i) [7+n*3] := by
  refine .add le_rfl ?_ (.empty (by rw [take_n,Blocks.shape];omega))
  exact ((Blocks.front n i).trans (Blocks.front n 0).symm).colEq (by omega)

theorem prior (n i : ℕ) : wt (7+n*3) (Blocks.B n (i+1)) = rho (row n i) :=
  ((init n (i+1)).value (Payment.leafs n i).1).trans (Payment.leafs n i).2

theorem descend {n i : ℕ} (p : Reach (7+n*3) T (Blocks.B n (i+1))) :
    ∃ s, Relation.ReflTransGen Step (T,s) (Blocks.B n (i+1),[7+n*3]) ∧
      RowStack (Blocks.B n 0) (7+n*3) T s ∧ Valid T s ∧ wt (7+n*3) T = cost T s := by
  have o := init n (i+1)
  have q := (Payment.leafs n i).1
  obtain ⟨s,k⟩ := o.of_reach q p
  obtain ⟨_,b,c⟩ := o.along q k
  exact ⟨s,k,b,c,(b.value c).trans (exact_cost c)⟩

theorem branch_path (n : ℕ) (l : i ≤ j) : Reach (7+n*3) (Blocks.B n i) (Blocks.B n j) := by
  induction j,l using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih =>
    have e : (Blocks.B n (j+1)).take (Blocks.B n j).n = Blocks.B n j := by
      rw [Blocks.B,term_n];exact term_head _ _
    have r := R5ZChainContinue.truncate (T:=Blocks.B n (j+1)) (x:=(Blocks.B n j).n)
      (d:=7+n*3) (by rw [Blocks.shape];omega) (by rw [Blocks.shape,Blocks.shape,Nat.succ_mul];omega)
    rw [e] at r;exact ih.trans r

def Window (n : ℕ) (T : Table) := ∃ i, Reach (7+n*3) T (Blocks.B n (i+1))

theorem together (u : Window n T) (v : Window n V) :
    ∃ i, Reach (7+n*3) T (Blocks.B n (i+1)) ∧ Reach (7+n*3) V (Blocks.B n (i+1)) := by
  obtain ⟨j,h⟩ := u;obtain ⟨k,l⟩ := v
  exact ⟨j+k,h.trans (branch_path _ (by omega)),l.trans (branch_path _ (by omega))⟩

theorem window_index {α : Ordinal.{0}} (l : α < rho (left n)) :
    ∃! T, Window n T ∧ wt (7+n*3) T = α := by
  rw [left,← Blocks.cofinal _ _ (by decide),Ordinal.lt_iSup_iff] at l
  obtain ⟨i,p⟩ := l
  obtain ⟨T,h,q⟩ := Segment.descend (p.le.trans_eq (prior n i).symm)
  refine ⟨T,⟨⟨i,h⟩,q⟩,?_⟩
  rintro V ⟨r,w⟩
  obtain ⟨j,b,c⟩ := together r ⟨i,h⟩
  exact unique b c (w.trans q.symm)

theorem window_order (u : Window n T) (v : Window n V) (l : d ≤ 7+n*3) :
    wt d T ≤ wt d V ↔ wt (7+n*3) T ≤ wt (7+n*3) V := by
  obtain ⟨_,h,k⟩ := together u v
  rw [reflects h k l,reflects h k le_rfl]
end R5ZChainContinue
