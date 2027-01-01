import R5ZChainBillChain

/-! 上游每个指定的首次超价记录，都在它自己的预算内产生单列超价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open TBMS.Native (Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
noncomputable section
variable {T U : Table} {p j n i m : ℕ} {y t : Cut} {q : T.Peak p (bare 4 1) 4}

theorem path_four (u : place i T) : Reach 4 T (Blocks.B 0 (i+1)) := by
  unfold place at u
  generalize Blocks.B 0 (i+1) = V at u ⊢
  induction u with
  | refl => exact .refl
  | tail _ e ih =>
    refine ih.tail ?_
    cases e with
    | take w l => exact .take w (by omega)
    | copy w q l v m => exact .copy w q (by omega) v m

theorem fail_active (b : Failure i j q y n t) (e : m ≤ n+1) {s : Cut}
    (w : code s = lot j y m) (v : R s < cap j) :
    ∃ α, Active i j (term q m) (rootAt 4 p m) (priorCol j (startCol j) y m) α y s := by
  have u := (path_four b.atRow).head (term_step q b.last le_rfl m)
  have f := copies q (of_forest b.shape) (by decide) m
  have g : code s = rowCode j (priorCol j (startCol j) y m) y := w.trans (expose _ _ _ _)
  have h := b.label.trans f.2.symm
  induction m generalizing s with
  | zero =>
    refine ⟨rho (row 0 i),?_,f.1,h,b.prior.le,g,v,u⟩
    rw [rootAt,zero_mul,add_zero,term_zero,take_take _ q.left,stable b.atRow];exact .start
  | succ m ih =>
    rw [next_col] at g
    obtain ⟨v',d,lt⟩ := previous g
    have w' : code v' = lot j y m := d.trans (expose _ _ _ _).symm
    obtain ⟨a,a',k⟩ := b.before m (by omega)
    obtain rfl : a = v' := R5PointAnchor.code_inj (a'.trans w'.symm)
    have f' := copies q (of_forest b.shape) (by decide) m
    obtain ⟨β,o⟩ := ih (by omega) w' (lt.trans v) ((path_four b.atRow).head (term_step q b.last le_rfl m))
      f' d (b.label.trans f'.2.symm)
    exact ⟨R y,append q b.last o k,f.1,h,le_rfl,by rw [next_col];exact g,v,u⟩

theorem failure (h : rho (row 0 i) < R (child C j)) (b : Failure i j q y n t) :
    ∃ U s d β z, Gap i j U s d β z ∧ Reach 4 U (term q (n+1)) ∧ R z ≤ R t ∧
      ∀ W, Edge 4 W U → Solvent i j (R z) W := by
  obtain ⟨_,v⟩ := fail_active b le_rfl b.word b.budget
  exact find h v b.deficit

theorem exclude (h : rho (row 0 i) < R (child C j)) (ok : ¬ Missing i j) : ¬ Break i j := by
  rintro ⟨_,_,_,_,_,_,b⟩
  obtain ⟨_,_,_,_,_,v,_⟩ := failure h b
  exact ok ⟨_,_,_,_,_,v⟩
end
end R5ZChainBill
