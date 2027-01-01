import R5ZFeeTreeTransfer
import R5ZFeeTreeScan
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
variable {q L n : ℕ} {g : Addr}

def Square (s : Expr) (q : ℕ) := ∀ k, k < q-3 → num s.val (3+k) = num s.val (q+k)

theorem square (f : FirstFrom (code s) 2 q d j) (b : (code s) g q (q+d)) (p : publicAt (code s) q)
    (tie : q+q = j+d+3) : Edge (code s) q d (j+d) ↔ ¬ Square s q := by
  have o := code_order s
  have u := f.over.start
  have z := f.over.width
  have t := f.over.bound_end.trans_eq (code_n _)
  have h := (show (code s).BelowCol q (q+d) from ⟨_,b⟩).trans (f.branch o ⟨_,b⟩)
  constructor
  · intro e sq
    have k : endpoint (code s) 3 = q := by
      have r := inside (s:=s) (by omega : 3 < len s)
      have r0 := sq 0 (by omega)
      change num s.val 3 = num s.val q at r0
      apply le_antisymm
      · by_contra! a
        exact r0.not_lt (larger (((block o (by rw [code_n];omega : 3 < (code s).n)).span q).mpr ⟨by omega,a⟩))
      by_contra! a
      obtain ⟨v,k⟩ := Nat.exists_eq_add_of_le r.1.le
      have l := sq v (by omega)
      rw [←k] at l
      have c := larger (interval o (.inr h) (by omega : q < q+v) (by omega))
      exact (r0.trans_lt (c.trans_eq l.symm)).not_ge (stopped (by omega) (by omega))
    have v := sq 0 (by omega)
    have a := at_stop (s:=s) (by omega : 3 < len s) (by omega) (by rw [k];exact v)
    rw [k] at a
    let L := q-3
    have w : 3+L=q := by unfold L;omega
    have w' : q+L=j+d := by omega
    have c := (edge_iff o f b p).mp e
    have eq : col (code s) 3 = col (code s) (3+L) := by rw [w,a]
    apply c (by decide : 2 ≤ 3) eq (by rw [w,w'];exact h : (code s).BelowCol (3+L) (q+L)) w'.le
    refine num_over eq (by decide) (by omega) (by omega) (by omega) ?_ (by rw [w'];exact larger h)
    intro i l r
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [show 3+k+L=q+k by omega];exact sq _ (by omega)
  intro n x L i l h0 y a w eq inside pre
  by_contra! v
  obtain rfl : x = 3 := by omega
  obtain rfl : q = i := by omega
  have rt : (code s).Return 3 (3+L) := by intro g x _;rw [eq]
  rw [←w] at v
  have k := (over_iff o rt (by omega)).mpr (show 3 < q ∧ q+L < (code s).n ∧ _ from
    ⟨by omega,by rw [code_n];omega,pre,v⟩)
  have l0 := (over_num eq (by decide) k).1
  apply n
  intro r l
  rw [show q+r=3+r+L by omega];exact l0 _ (by omega) (by omega)

def lateScan (w : List ℕ) (X : ℕ) := (List.range w.length).all fun x =>
  let y := ystop w x
  decide (2 ≤ x → y < w.length → X+1 < ystop w y → num w x = num w y → readTree w y ≤ readTree w x)

theorem suffix_scan (f : FirstFrom (code s) 2 q d j) (b : (code s) g q (q+d)) (p : publicAt (code s) q)
    (e : Edge (code s) q d (j+d)) : Suffix (code s) (j+d) ↔ lateScan s.val (j+d) = true := by
  have o := code_order s
  rw [lateScan,List.all_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  constructor
  · intro h x t u l _ r
    have k := criterion.mp ((Boundary.split o f b p).mpr ⟨e,h⟩) u t
    rw [end_at (ystop_range t)] at k
    rw [readTree_eq l,readTree_eq t]
    exact k l r
  intro h
  apply ((Boundary.split o f b p).mp _).2
  apply criterion.mpr
  intro x a l _ y r
  by_cases m : j+d+1 < endpoint (code s) (endpoint (code s) x)
  · have z := h x l a
    rw [← end_at (ystop_range l)] at z
    rw [end_at (ystop_range y)] at m
    rw [← readTree_eq l,← readTree_eq y]
    exact z y m r
  have u := (inside l).1
  have k := at_stop l y r
  obtain ⟨L,w⟩ := Nat.exists_eq_add_of_le u.le
  change endpoint (code s) x < len s at y
  change tree s (endpoint (code s) x) ≤ tree s x
  rw [w] at m k y u ⊢
  by_contra! h0
  obtain ⟨i,v,t⟩ := witness k (by omega) (by omega) y h0
  have z := ((block o (over_root t).2).span _).mp v
  exact (edge_iff o f b p).mp e a k v (by omega) t

theorem tie_review (head : s.val.take 3 = [1,2,4]) (f : FirstFrom (code s) 2 q d j)
    (top : SlotMax (code s) (q+d) q g) (fee : secondRow < g) (p : publicAt (code s) q)
    (tie : q+q = j+d+3) : Review s q d j g ↔ ¬ Square s q ∧ lateScan s.val (j+d) = true := by
  rw [← square f top.bit p tie]
  constructor
  · intro r
    exact ⟨r.2.1,(suffix_scan f top.bit p r.2.1).mp r.2.2.1⟩
  rintro ⟨e,l⟩
  exact review head f top fee p (scan_iff.mpr ((Boundary.split (code_order _) f top.bit p).mpr
    ⟨e,(suffix_scan f top.bit p e).mpr l⟩))

end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
