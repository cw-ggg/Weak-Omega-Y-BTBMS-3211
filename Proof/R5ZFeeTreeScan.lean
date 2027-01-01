import R5ZFeeTreeExpanded
import R5ZStableEntryYCut
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
variable {s t : Expr} {A : Table} {x y k i j d : ℕ}
open R5ZStableEntryY

def readTree (w : List ℕ) (x : ℕ) := (w.drop x).take (ystop w x - x)

def scan (w : List ℕ) := (List.range w.length).all fun x =>
  let y := ystop w x
  decide (2 ≤ x → y < w.length → num w x = num w y → readTree w y ≤ readTree w x)

theorem readTree_eq (a : x < len s) : readTree s.val x = tree s x := by
  rw [tree,slice,end_at (ystop_range a)];rfl

theorem scan_iff : scan s.val = true ↔ TreeOrder (code s) := by
  rw [criterion,scan,List.all_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  constructor
  · intro a x z l
    rw [end_at (ystop_range l)]
    intro y b e
    change y < len s at b
    rw [←readTree_eq l,←readTree_eq b]
    exact a _ l z b e
  intro a x b z l e
  have k := a z b
  rw [end_at (ystop_range b)] at k
  rw [readTree_eq b,readTree_eq l]
  exact k l e

theorem through (o : A.Ordered) : Through A k ↔ TreeOrder (A.take (k+1)) := by
  rw [←closed_iff (o.take _)]
  have e := take_same A (k+1)
  constructor
  · intro c x d i l a b t
    have u := t.bound_end
    rw [take_n] at u
    have y := t.start
    rw [e.colEq (by omega : x < k+1),e.colEq (by omega : x+d < k+1)] at a
    exact c l a ⟨_,(e (by omega : i+d < k+1)).mp b.choose_spec⟩ (by omega) (t.change (e.symm.restrict (by omega)))
  intro c x d i l a b h t
  have y := t.start
  rw [← e.colEq (by omega : x < k+1),← e.colEq (by omega : x+d < k+1)] at a
  exact c l a ⟨_,(e (by omega : i+d < k+1)).mpr b.choose_spec⟩ (t.change (e.restrict (by omega)))

variable {q n : ℕ} {g : Addr} {a b : Expr}

theorem edge_scan (f : FirstFrom (code s) 2 q d j) (h : (code s) g q (q+d))
    (p : publicAt (code s) q) : Edge (code s) q d (j+d) ↔ scan (s.val.take (j+d+1)) = true := by
  rw [edge_iff (code_order _) f h p,through (code_order _),←code_take,←scan_iff];rfl

def Review (s : Expr) (q d j : ℕ) (g : Addr) :=
  TreeOrder (code s) ∧ Edge (code s) q d (j+d) ∧ Suffix (code s) (j+d) ∧
  Readable (code s) original ∧ Trials s q d j g ∧
  ∀ ⦃a b n⦄, ActualTrial s a b q d j g n →
    Result (code a) (code b) q d ∧ CommonPrice (code s) (code a) q ∧
    CommonPrice (code s) (code b) (q+d) ∧ Expanded (code s) (code a) (code b) q d j

theorem review (head : s.val.take 3 = [1,2,4]) (f : FirstFrom (code s) 2 q d j)
    (top : SlotMax (code s) (q+d) q g) (fee : secondRow < g) (p : publicAt (code s) q)
    (check : scan s.val = true) : Review s q d j g := by
  have t := scan_iff.mp check
  obtain ⟨e,k⟩ := (Boundary.split (code_order _) f top.bit p).mp t
  obtain ⟨l,m⟩ := assembled head f top fee p t
  refine ⟨t,e,k,m,l,?_⟩
  intro a b n u
  have h := cross head f top fee u
  exact ⟨each f top fee p e u,h.1,h.2,expanded f top u⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
