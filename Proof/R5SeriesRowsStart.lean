import R5SeriesRowsSolve
import R5SeriesStairs

/-! 把普通 J 的双头送到阶梯中的任意一列，反向在阶梯起点配对。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child)
open R5TriProbe (R node)
open R5Series.Ord (Jk V)
open Layer (Points only more)
open Grid (H GH)
noncomputable section
variable {A : Table} {K n j i m x t : ℕ} {δ : Bool}

theorem S_cross (K n : ℕ) : Cross (S K n) 2 1 :=
  (high_cross _).next (nine_peak K) (by decide) n

theorem U_cross (K n t : ℕ) : Cross (U K n t) 2 1 :=
  (S_cross K (n+1)).next (stairPeak K n) (by omega) t

theorem low (w : Lines A x n labels) : A G 2 x ∧ A H 2 x := by
  have o := w.start
  exact ⟨Table.lower o.2 (Loc.of_bit ((branch o.2 (by decide : 0 < 2) GH.le).mp o.1)) GH.le,o.2⟩

theorem S_chain (K n : ℕ) : Linked (S K n) 2 (S K n).n := by
  induction n with
  | zero =>
    intro i l h
    rw [S_width] at h
    rcases (show i < 4 ∨ i = 4 by omega) with g|rfl
    · have v := begin_chain (by omega : 1 ≤ K+1) l g
      rw [← S_take K 0] at v;exact (take_bit.mp v).2
    exact (low (S_last K 0)).1
  | succ n ih =>
    intro i l h
    rw [S_width] at h
    rcases (show i < 5+n ∨ i = 5+n by omega) with g|rfl
    · have v := ih l (by rw [S_width];exact g)
      rw [← S_step K n] at v;exact (take_bit.mp v).2
    exact (low (S_lines K n)).1

theorem S_start (K n : ℕ) (d : δ = true → n = 0) :
    Trace δ (S (K+1) n) (code (Jk (K+1))).columns (more only (4+n) 2) := by
  let A := S (K+1) n
  have w : A.n = 5+n := S_width _ _
  have b : wt 2 (A.take 4) = R (node (K+1)) := by
    rw [← take_take _ (by decide : 4 ≤ 5),S_take,begin4 (by omega : 1 ≤ K+2),R5Series.lifted (by omega : 1 ≤ K+2),base_eq]
  have g : Trace δ (A.take (4+n)) (code (node (K+1))).columns only := by
    refine .base (by rw [take_n,w];omega) ((S_cross _ _).take _) ?_ (Ord.node_ready _) ?_
    · intro i l h
      exact take_bit.mpr ⟨(lt_min_iff.mp h).1,S_chain _ _ l (lt_min_iff.mp h).2⟩
    cases δ
    · rw [← b]
      cases n with
      | zero => exact le_refl _
      | succ n =>
        have u := wt_take (d:=2) (A:=A.take (4+(n+1))) (m:=4) (by decide) (by rw [take_n,w];omega)
        rw [take_take _ (by omega)] at u;exact u.le
    have e := d rfl
    rw [e];exact b.le
  let u : Family := fun _ => (2,0)
  have q : Mark δ A (4+n) (n+2) labels 2 u := by
    have s := S_last (K+1) n
    refine ⟨s,le_rfl,?_,?_,?_⟩
    · cases δ <;> simp [Rel];exact d rfl
    · intro i l h
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact (low s).1
      exact (low s).2
    intro eq i k l h a
    have t := d eq
    subst n
    have y : (board (nine (K+1))) (Row (labels i)) k 4 :=
      (term_pre _ _ (by decide : 4 < 5)).mp a
    change k ≤ 2
    rcases (high_four_edges _).mp y with ⟨_,z⟩|⟨_,z⟩ <;> omega
  have s : PointsTo only 2 u := fun ⦃_⦄ _ => ⟨rfl,rfl⟩
  have r := Trace.mark (by omega : A.n=4+n+1) (S_cross _ _) g q s
  rw [show (code (node (K+1))).columns.length = 2 by rw [Ord.node_eq];rfl] at r
  rw [Ord.codeJ,TBMS.Native.Expr.columns];exact r

end
end R5Series.Rows
