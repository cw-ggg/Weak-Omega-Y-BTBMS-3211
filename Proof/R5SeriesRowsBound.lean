import R5SeriesRowsStart

/-! 阶梯的最后一条高边与普通同父裸头双向比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child band seam)
open R5TriProbe (R)
open R5Series.Ord (Jk V)
open Layer (Points)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A : Table} {K n j i m x t : ℕ} {δ : Bool}

theorem head_band (n w v : ℕ) : heads n (fun _ => (w,v)) = band (v+1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [snoc,R5PointAnchor.band_succ,ih]

theorem lower (K n : ℕ) : R (V (K+1) (n+2)) ≤ wt 2 (S (K+1) (n+1)) := by
  have t := S_start (δ:=false) K n (by simp)
  have w : (S (K+1) (n+1)).n = 5+n+1 := by rw [S_width];omega
  let u : Family := fun _ => (4+n,2)
  have q : Mark false (S (K+1) (n+1)) (5+n) (n+3) labels (n+3) u :=
    ⟨S_lines _ _,by omega,show n+3 ≤ n+3 from le_rfl,fun h _ => S_edge _ _ h,by simp⟩
  have r := Trace.mark w (S_cross _ _) (by rw [S_step];exact t) q
    (show PointsTo (Layer.more Layer.only (4+n) 2) (n+3) u from fun ⦃_⦄ _ => .inr ⟨rfl,rfl⟩)
  exact solve false _ (y:=V (K+1) (n+2)) r (by rw [Ord.codeV,TBMS.Native.Expr.columns];unfold u;rw [head_band])

def Upper (k n j : ℕ) (A : Table) := ∃ P, Trace true A (code (child (V k (n+2)) j)).columns P ∧
    P (4+j) (2+j)

theorem Upper.add (t : Upper K n j (A.take (5+j))) (w : A.n = 5+j+1) (c : Cross A 2 1)
    (b : Lines A (5+j) m labels) (v : ∀ {i}, i < m → A (Row (labels i)) (4+j) (5+j))
    (l : m ≤ n+2) : Upper K n (j+1) A := by
  obtain ⟨P,t,s⟩ := t
  let u : Family := fun _ => (4+j,2+j)
  have q : Mark true A (5+j) m labels (n+2) u := by
    refine ⟨b,by omega,l,fun h _ => v h,?_⟩
    intro _ i k _ _ y;have := lt y;change k ≤ 4+j;omega
  have e : seam (n+2) j = heads (n+2) u := by
    unfold u;rw [head_band,seam,show 2-(n+2)=0 by omega,List.replicate_zero,List.append_nil,
      show 3+j=2+j+1 by omega];rfl
  unfold Upper
  rw [Ord.Vstep,e]
  refine ⟨_,Trace.mark w c t q (fun ⦃_⦄ _ => s),.inr ⟨by omega,?_⟩⟩
  rw [Ord.Vcols,Ord.Jcols,List.length_append,List.length_map,List.length_range]
  change _ = 3+j;omega

theorem start_upper (K n j : ℕ) (l : j ≤ n) : Upper (K+1) n j (S (K+1) j) := by
  induction j with
  | zero =>
    unfold Upper;rw [Ord.Vstart]
    exact ⟨_,S_start K 0 (fun _ => rfl),.inr ⟨rfl,rfl⟩⟩
  | succ j ih =>
    refine Upper.add ?_ (by rw [S_width];omega) (S_cross _ _) (S_lines _ _) (S_edge _ _) (by omega)
    rw [S_step];exact ih (by omega)

theorem full_upper (K n t : ℕ) : Upper (K+1) n (n+t) (U (K+1) n t) := by
  induction t with
  | zero => rw [U_zero];exact start_upper K n n le_rfl
  | succ t ih =>
    rw [← Nat.add_assoc]
    refine Upper.add ?_ (by rw [U_width];omega) (U_cross _ _ _) (m:=n+2) ?_ ?_ le_rfl
    · rw [← Nat.add_assoc,U_step];exact ih
    · rw [← Nat.add_assoc];exact U_lines _ _ _
    intro i k;rw [← Nat.add_assoc,← Nat.add_assoc];exact U_edge _ _ _ k

theorem stair_rank (K n : ℕ) : wt 2 (S (K+1) (n+1)) = R (V (K+1) (n+2)) := by
  apply le_antisymm _ (lower K n)
  rw [wt_limit (stairPeak (K+1) n) (by rw [S_width];omega) (by omega)]
  apply Ordinal.iSup_le
  intro t
  obtain ⟨_,p,_⟩ := full_upper K n t
  have z : wt 2 (U (K+1) n t) ≤ R (child (V (K+1) (n+2)) (n+t)) := solve true _ p rfl
  exact z.trans (R5PointAnchor.smaller (Ord.Vlive _ _).ne _).le

end
end R5Series.Rows
