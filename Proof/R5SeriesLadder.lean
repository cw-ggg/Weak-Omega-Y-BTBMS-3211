import R5SeriesLayerSolve
import R5SeriesSevenPeak

/-! 普通侧任意相邻裸头的子项，以及高位局部秩还原。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series
open R5PointAnchor (code child Live rank_limit band seam)
open R5WReselectReview (Cut)
open R5TriProbe (R node)
open Ordinal
open scoped Ordinal
noncomputable section
namespace Ord
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor

theorem Vcols (k t n : ℕ) : (code (child (V k t) n)).columns =
    (code (Jk k)).columns ++ (List.range n).map (R5PointAnchor.seam t) := by
  have eq : code (V k t) = (code (Jk k)).snoc ((band 3 t).snoc 3 .nil) := by rw [codeV,band_succ]
  have h := public_child (p:=2) (c:=duo) eq
    (by simp [Naked,duo,bare,Column.entries])
    (by intro v a;rw [band_entries] at a;rw [List.eq_of_mem_replicate a])
    (by rw [Jcols];rfl) n
  rw [h,Jcols]
  congr 1
  have f (j : ℕ) : pieceAt 2 1 j (band 3 t) duo [] = [R5PointAnchor.seam t j] := by
    rw [pieceAt,front,raised_entries,band_entries,List.map_replicate,List.length_replicate]
    have q : duo.entries = List.replicate 2 (1,Expr.nil) := rfl
    rw [q,List.drop_replicate]
    simp [R5PointAnchor.seam,raised,bump,raise]
  change ((List.range n).flatMap fun j => pieceAt 2 1 j (band 3 t) duo []) = _
  simp_rw [f]
  generalize List.range n = v
  induction v <;> simp_all

theorem Vstep (k t n : ℕ) : (code (child (V k t) (n+1))).columns =
    (code (child (V k t) n)).columns ++ [R5PointAnchor.seam t n] := by
  rw [Vcols,Vcols,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]

theorem Vstart (k t : ℕ) : child (V k t) 0 = Jk k := by
  apply code_inj;apply Scope.cols_inj;rw [Vcols];simp

theorem Vlive (k t : ℕ) : Live (code (V k t)) := by
  rw [codeV,band_succ];exact ⟨_,_,_,_,rfl⟩

end Ord
open OmegaY.Normalization.Scale.Table
open OmegaY.PTO (rho b)
variable {K t n : ℕ} {g : OmegaY.Normalization.Scale.Addr} {z : 1 ≤ t ∧ t ≤ K+10}

theorem restore_child (p : (board (high (K+1) t z)).Peak 5 g 4)
    (s : Attached (board (high (K+1) t z)) 0 2) {x : Cut}
    (y : EqualFixed (term p n) x) : rho (OmegaY.PTO.child (high (K+1) t z) n) = R x := by
  have e : (term p n).take 4 = prev (K+1) 0 := by
    rw [term_cut _ _ (by decide),← take_take _ (by decide : 4 ≤ 5),high_head,prev,wrow_zero]
  have l := wt_take (d:=2) (m:=4) (by decide) (A:=term p n)
    (by rw [term_n];exact (show 4 < 5 by decide).trans_le (border_ge _ _ _))
  rw [e,prev_zero,y.eq] at l
  rw [← core,native _ (high_size _) p,wt_power (cross_zero _ _) (by decide : 0 < 2)
    (s.next p (by decide) _),term_cut _ _ (by decide),high_2,y.eq,
    show wt 0 (base (K+2)) = b (K+2) from core _]
  exact R5TriAnchor.attach_fixed (fixed (by omega)) y.fixed l

theorem restore_top (u : 1 < t) {x : Cut} (v : Live (code x))
    (l : ∀ n, rho (OmegaY.PTO.child (high (K+1) t z) n) = R (child x n)) :
    rho (high (K+1) t z) = R x := by
  have q : (⨆ n, rho (OmegaY.PTO.child (high (K+1) t z) n)) = rho (high (K+1) t z) :=
    R5PointWeak.Seam.ext_lub (by omega : 1 ≤ K+2) z u
  rw [← q,rank_limit v];exact congrArg iSup (funext l)

end
end R5Series
