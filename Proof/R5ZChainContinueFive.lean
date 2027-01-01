import R5ZChainContinueLoop

/-! 在第 5 列计秩，末端 t 的所有孩子是只能删尾的一串 p，故相对贡献恰为 ω。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5ZChain (hi)
open Ordinal
open scoped Ordinal
variable {T V : Table} {a n p d x j r : ℕ} {h : Addr}

theorem blocked (w : T.n = x+1) (q : T.Peak x h a) (l : a < d) (u : d ≤ x) :
    wt d T = Order.succ (wt d (T.take x)) := by
  refine le_antisymm (wt_le ?_) (Order.succ_le_iff.mpr (lt_wt (.take w u)))
  intro V e
  cases e with
  | take y _ => rw [Nat.succ.inj (y.symm.trans w)];exact Order.lt_succ _
  | copy y b f _ _ =>
    obtain rfl := Nat.succ.inj (y.symm.trans w)
    obtain ⟨_,rfl⟩ := q.unique b;omega

theorem Arm.tip_rank (o : Arm T p r) (n : ℕ) :
    wt (r+1) (term o.tip n) = wt (r+1) (T.take p) + (↑n+1) := by
  have l := o.begin
  induction n with
  | zero =>
    rw [term_zero,blocked (q:=o.root.transport ((take_same T (p+1)).symm (Nat.lt_succ_self p)))
      (by rw [take_n];have := o.length;omega) (Nat.lt_succ_self _) l,take_take _ (Nat.le_succ _),
      Nat.cast_zero,zero_add,Order.succ_eq_add_one]
  | succ n ih =>
    have top := renew_at o.tip (by omega) o.root n
    have e : (term o.tip (n+1)).n = border (p+1) p n+1 := by
      rw [term_n,border,border,Nat.succ_mul];omega
    rw [blocked e top (Nat.lt_succ_self _) (by unfold border;omega),term_head,ih,Order.succ_eq_add_one,Nat.cast_succ,add_assoc]

theorem Arm.empty (o : Arm T p r) (w : T.n = p+2) : wt (r+1) T = wt (r+1) (T.take p) + ω := by
  rw [wt_limit o.tip w o.begin]
  simp_rw [o.tip_rank]
  apply le_antisymm
  · apply Ordinal.iSup_le;intro n
    exact add_le_add_right (by rw [← Nat.cast_succ];exact (Ordinal.natCast_lt_omega0 _).le) _
  apply le_of_forall_lt;intro α h
  rcases lt_or_ge α (wt (r+1) (T.take p)) with l|l
  · exact l.trans_le ((le_self_add).trans (Ordinal.le_iSup (fun n : ℕ => wt (r+1) (T.take p)+(↑n+1)) 0))
  have k : α - wt (r+1) (T.take p) < ω := by
    by_contra! b;exact h.not_ge ((add_le_add_right b _).trans_eq (Ordinal.add_sub_cancel_of_le l))
  obtain ⟨n,e⟩ := Ordinal.lt_omega0.mp k
  rw [← Ordinal.add_sub_cancel_of_le l,e]
  exact (add_lt_add_right (by rw [← Nat.cast_succ];exact Nat.cast_lt.mpr (Nat.lt_succ_self n)) _).trans_le
    (Ordinal.le_iSup (fun n : ℕ => wt (r+1) (T.take p)+(↑n+1)) n)
end R5ZChainContinue
