import R5ZBareNativeStairs
import R5ZBareNativeOrd
/-! 空、动态附高两列作私有前缀。第 6 列后的真实行对照普通的同父裸头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZBareNative
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series R5Series.Rows R5ZChain.HZY
open R5PointAnchor (code child band seam)
open R5TriProbe (R)
open Layer (Points only)
open Ordinal
noncomputable section
variable {B : Table} {n j i m x t : ℕ} {δ : Bool}

theorem S_cross (v : Setup B) (n : ℕ) : Cross (S v n) 2 1 := v.cross.next v.tip (by decide) _

theorem U_cross (v : Setup B) (n t : ℕ) : Cross (U v n t) 2 1 :=
  (S_cross v (n+1)).next (stairPeak v n) (by omega) t

theorem low (w : Lines B x n labels) : B G 2 x ∧ B Grid.H 2 x := by
  have o := w.start
  exact ⟨Table.lower o.2 (Loc.of_bit ((branch o.2 (by decide : 0 < 2) Grid.GH.le).mp o.1)) Grid.GH.le,o.2⟩

theorem chain (v : Setup B) (n : ℕ) : Linked (S v n) 2 (S v n).n := by
  induction n with
  | zero =>
    intro i l h
    rw [S_width] at h
    rcases (show i < 6 ∨ i = 6 by omega) with g|rfl
    · exact (term_pre v.tip 0 (by omega : i < 7)).mpr (v.link l g)
    exact (low (S_last v 0)).1
  | succ n ih =>
    intro i l h
    rw [S_width] at h
    rcases (show i < 7+n ∨ i = 7+n by omega) with g|rfl
    · have a := ih l (by rw [S_width];exact g)
      rw [← S_step v n] at a;exact (take_bit.mp a).2
    exact (low (S_lines v n)).1

theorem start (v : Setup B) (n : ℕ) (d : δ = true → n = 0) :
    Trace δ (S v n) J0.columns (Layer.more only (6+n) 2) := by
  let T := S v n
  have w : T.n = 7+n := S_width _ _
  have b : wt 2 (T.take 6) = R A := by unfold T;rw [S,term_cut _ _ (by decide)];exact v.base
  have g : Trace δ (T.take (6+n)) (code A).columns only := by
    refine .base (by rw [take_n,w];omega) ((S_cross v n).take _) ?_ ready ?_
    · intro i l h
      exact take_bit.mpr ⟨(lt_min_iff.mp h).1,chain v n l (lt_min_iff.mp h).2⟩
    cases δ
    · rw [← b]
      cases n with
      | zero => exact le_refl _
      | succ n =>
        have u := wt_take (d:=2) (A:=T.take (6+(n+1))) (m:=6) (by decide) (by rw [take_n,w];omega)
        rw [take_take _ (by omega)] at u;exact u.le
    rw [d rfl];exact b.le
  let u : Family := fun _ => (2,0)
  have q : Mark δ T (6+n) (n+2) labels 2 u := by
    have s := S_last v n
    refine ⟨s,le_rfl,?_,?_,?_⟩
    · cases δ <;> simp [Rows.Rel];exact d rfl
    · intro i l h
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact (low s).1
      exact (low s).2
    intro eq i k l h a
    have t := d eq
    subst n
    have y : B (Row (labels i)) k 6 := (term_pre v.tip 0 (by decide : 6 < 7)).mp a
    exact (v.stamp.limit y).elim And.right And.right
  have s : PointsTo only 2 u := fun ⦃_⦄ _ => ⟨rfl,rfl⟩
  have r := Trace.mark (by omega : T.n=6+n+1) (S_cross v n) g q s
  rw [width] at r
  exact r

theorem lower (a : Setup B) (n : ℕ) : R (V (n+2)) ≤ wt 2 (S a (n+1)) := by
  have t := start (δ:=false) a n (by simp)
  have w : (S a (n+1)).n = 7+n+1 := by rw [S_width];omega
  let u : Family := fun _ => (6+n,2)
  have q : Mark false (S a (n+1)) (7+n) (n+3) labels (n+3) u :=
    ⟨S_lines _ _,by omega,show n+3 ≤ n+3 from le_rfl,fun h _ => S_edge _ _ h,by simp⟩
  have r := Trace.mark w (S_cross _ _) (by rw [S_step];exact t) q
    (show PointsTo (Layer.more Layer.only (6+n) 2) (n+3) u from fun ⦃_⦄ _ => .inr ⟨rfl,rfl⟩)
  exact solve false _ (y:=V (n+2)) r (by rw [row,TBMS.Native.Expr.columns];unfold u;rw [head_band])

def Upper (n j : ℕ) (A : Table) := ∃ P, Trace true A (code (child (V (n+2)) j)).columns P ∧
    P (6+j) (2+j)

theorem Upper.add {A : Table} (t : Upper n j (A.take (7+j))) (w : A.n = 7+j+1) (c : Cross A 2 1)
    (b : Lines A (7+j) m labels) (v : ∀ {i}, i < m → A (Row (labels i)) (6+j) (7+j))
    (l : m ≤ n+2) : Upper n (j+1) A := by
  obtain ⟨P,t,s⟩ := t
  let u : Family := fun _ => (6+j,2+j)
  have q : Mark true A (7+j) m labels (n+2) u := by
    refine ⟨b,by omega,l,fun h _ => v h,?_⟩
    intro _ i k _ _ y;have := lt y;change k ≤ 6+j;omega
  have e : seam (n+2) j = heads (n+2) u := by
    unfold u;rw [head_band,seam,show 2-(n+2)=0 by omega,List.replicate_zero,List.append_nil,
      show 3+j=2+j+1 by omega];rfl
  unfold Upper
  rw [more,e]
  refine ⟨_,Trace.mark w c t q (fun ⦃_⦄ _ => s),.inr ⟨by omega,?_⟩⟩
  rw [next,List.length_append,three,List.length_map,List.length_range]
  omega

theorem start_upper (a : Setup B) (n j : ℕ) (l : j ≤ n) : Upper n j (S a j) := by
  induction j with
  | zero =>
    unfold Upper;rw [next,List.range_zero,List.map_nil,List.append_nil]
    exact ⟨_,start a 0 (fun _ => rfl),.inr ⟨rfl,rfl⟩⟩
  | succ j ih =>
    refine Upper.add ?_ (by rw [S_width];omega) (S_cross _ _) (S_lines _ _) (S_edge _ _) (by omega)
    rw [S_step];exact ih (by omega)

theorem full_upper (a : Setup B) (n t : ℕ) : Upper n (n+t) (U a n t) := by
  induction t with
  | zero => rw [U_zero];exact start_upper a n n le_rfl
  | succ t ih =>
    rw [← Nat.add_assoc]
    refine Upper.add ?_ (by rw [U_width];omega) (U_cross _ _ _) (m:=n+2) ?_ ?_ le_rfl
    · rw [← Nat.add_assoc,U_step];exact ih
    · rw [← Nat.add_assoc];exact U_lines _ _ _
    intro i k;rw [← Nat.add_assoc,← Nat.add_assoc];exact U_edge _ _ _ k

theorem stair_rank (a : Setup B) (n : ℕ) : wt 2 (S a (n+1)) = R (V (n+2)) := by
  apply le_antisymm _ (lower a n)
  rw [wt_limit (stairPeak a n) (by rw [S_width];omega) (by omega)]
  apply Ordinal.iSup_le
  intro t
  obtain ⟨_,p,_⟩ := full_upper a n t
  have z : wt 2 (U a n t) ≤ R (child (V (n+2)) (n+t)) := solve true _ p rfl
  exact z.trans (R5PointAnchor.smaller (vLive _).ne _).le


end
end R5ZBareNative
