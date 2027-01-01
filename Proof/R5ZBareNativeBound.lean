import R5ZBareNativeTrace
/-! 两个真实母项的绝对秩。以同一首宽插入整段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZBareNative
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series R5ZChain.HZY R5ZBareSchedule
open R5PointAnchor (code child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
noncomputable section

theorem equal : R X = rho Y := by
  obtain ⟨s,w,p,_⟩ := peak
  let v : Setup (board s) := ⟨w,p⟩
  rw [R5PointAnchor.rank_limit live,←w.weight,wt_limit p w.size (by decide)]
  apply le_antisymm
  · apply Ordinal.iSup_le; intro n
    apply le_trans _ (Ordinal.le_iSup _ (n+1))
    exact ((R5PointAnchor.increasing live).monotone (Nat.le_add_right n 2)).trans_eq (stair_rank v n).symm
  apply Ordinal.iSup_le;intro n
  apply le_trans _ (Ordinal.le_iSup _ (n+2))
  have g : wt 2 (S v n) < wt 2 (S v (n+1)) := by
    rw [←S_step v n];exact wt_take (by omega) (by rw [S_width];omega)
  exact (g.trans_eq (stair_rank v n)).le

theorem strict : R X < rho (R5ZFullPairRank.y false 1) := equal.trans_lt earlier

theorem base_fit : R5ZBareSchedule.Fits X 5 := from_branch strict

theorem branch_fit (n : ℕ) : R5ZBareSchedule.Fits (V n) 5 := same_width base_fit live.ne n

theorem second_fit (n m : ℕ) : R5ZBareSchedule.Fits (child (V n) m) 5 :=
  same_width (branch_fit n) (vLive n).ne m

theorem advance : R Zero.X < R X ∧ R X < rho Roof.upper := by
  rw [←Zero.equal.equal,equal,R5ZChain.compare,R5ZChain.compare,digits,Zero.word,Roof.upper_word]
  decide
end
end R5ZBareNative
