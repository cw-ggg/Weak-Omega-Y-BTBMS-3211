import R5SeriesRowsBound

/-! 末 9 对应带附高的普通点，其正下标孩子按一位偏移对应。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series
open R5TriProbe (R)
open R5WReselectReview (Cut)
open Ordinal
open scoped Ordinal
noncomputable section
namespace Ord
open R5PointAnchor
open TBMS.Native

theorem ready_V (k t : ℕ) : Ready (code (V k t)).columns := by
  rw [codeV,Expr.columns]
  have s := M_ready k 0
  rw [M_zero] at s
  exact s.more (by simp [clear_band _ _ (by decide : 0 < 3)])

theorem Vready (k t n : ℕ) : Ready (code (child (V k t) n)).columns := by
  rw [Vcols]
  have s := M_ready k 0
  rw [M_zero] at s
  apply s.more
  intro c m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact clear_seam _ _

theorem Vlink (k t n : ℕ) : Link (code (child (V k (t+1)) n)).columns (3+n) := by
  induction n with
  | zero => rw [Vstart,Jcols];exact .stop (by decide) rfl
  | succ n ih =>
    rw [Vstep]
    apply Link.follow (by omega) _ (seam_flat (t+1) n) (seam_first t n) (ih.more _)
    have length : (code (child (V k (t+1)) n)).columns.length = 3+n := by
      rw [Vcols,List.length_append,List.length_map,List.length_range,Jcols];rfl
    rw [List.getElem?_append_right (by omega),length,show 3+(n+1)-1-(3+n) = 0 by omega];rfl

theorem Vfixed (k t : ℕ) : ω ^ R (V k (t+1)) = R (V k (t+1)) := by
  apply fixed_of_growth (Vlive _ _)
  intro n
  apply payoff (Vready _ _ _)
  apply (Vlink k t n).back (seam_first t n)
  rw [Expr.columns,Vstep]

theorem peakLive (k : ℕ) : Live (code (peak k)) := ⟨_,_,_,_,code_peak k⟩

theorem peakSup (k : ℕ) : R (peak k) = ⨆ n, R (V k (n+2)) := by
  rw [rank_limit (peakLive k)]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact ((increasing (peakLive k)).monotone (Nat.le_add_right n 2)).trans (Ordinal.le_iSup _ n)
  exact Ordinal.iSup_le (fun n => Ordinal.le_iSup _ (n+2))

end Ord

open OmegaY.PTO (rho child)
open R5Series.Ord (V)

theorem nineSub (K n : ℕ) : EqualFixed (term (nine_peak (K+1)) (n+1)) (V (K+1) (n+2)) :=
  ⟨Rows.stair_rank K n,Ord.Vfixed _ _,Ord.ready_V _ _⟩

theorem nine_children (K n : ℕ) : rho (child (nine (K+1)) (n+1)) = R (V (K+1) (n+2)) :=
  restore_child (nine_peak (K+1)) (nine_attach _) (nineSub K n)

theorem nine_zero (K : ℕ) : rho (child (nine (K+1)) 0) = R (Ord.Jk (K+1)) := by
  have q : child (nine (K+1)) 0 = R5PointWeak.Seam.entry (K+2) :=
    R5PointWeak.Seam.ext_zero (by omega) (by omega)
  rw [q,jump_eq]

theorem nine_eq (K : ℕ) : rho (nine (K+1)) = R (Ord.peak (K+1)) := by
  have v : (⨆ n, rho (child (nine (K+1)) n)) = rho (nine (K+1)) :=
    R5PointWeak.Seam.ext_lub (by omega : 1 ≤ K+2) (by omega) (by decide : 1 < 9)
  rw [← v,Ord.peakSup]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    refine le_trans (OmegaY.PTO.child_mono _ (Nat.le_succ n)) ?_
    change rho (child (nine (K+1)) (n+1)) ≤ _
    rw [nine_children];exact Ordinal.le_iSup _ n
  apply Ordinal.iSup_le
  intro n
  rw [← nine_children];exact Ordinal.le_iSup _ (n+1)

end
end R5Series
