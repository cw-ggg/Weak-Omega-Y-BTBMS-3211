import R5ZChainBillSeed

/-! 末数 23 的秩就是两个原生截点之间换算函数的首个不动点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {T : Table} {i : ℕ} {α : Ordinal.{0}}

theorem orbit (i : ℕ) : rho (row 0 i) ≤ convert^[i+4] 0 ∧ convert^[i+4] 0 < rho (left 0) := by
  have h (n : ℕ) : convert^[n] 0 < rho (left 0) := by
    induction n with
    | zero => exact zero_le.trans_lt seed.2
    | succ n ih => rw [Function.iterate_succ_apply'];exact (strict ih).trans_eq (outside_value le_rfl)
  refine ⟨?_,h _⟩
  induction i with
  | zero =>
    rw [← seed.1,show 0+4 = 4 by decide]
    change convert (ω*ω) ≤ convert (convert (convert (convert 0)))
    rw [start_value]
    exact strict.monotone (launch.2.trans (strict.monotone launch.1))
  | succ i ih =>
    rw [← next,show i+1+4 = i+4+1 by omega,Function.iterate_succ_apply']
    exact strict.monotone ih

theorem least (h : convert α ≤ α) : rho (left 0) ≤ α := by
  have m (n : ℕ) : convert^[n] 0 ≤ α := by
    induction n with
    | zero => exact zero_le
    | succ n ih => rw [Function.iterate_succ_apply'];exact (strict.monotone ih).trans h
  rw [left,← Blocks.cofinal _ _ (by decide)]
  exact Ordinal.iSup_le fun i => (orbit i).1.trans (m _)

theorem fixed : rho (left 0) = Ordinal.nfp convert 0 :=
  (least (Ordinal.nfp_fp normal _).le).antisymm (Ordinal.nfp_le_fp strict.monotone zero_le (outside_value le_rfl).le)

theorem grows (l : α < rho (left 0)) : α < convert α := lt_of_not_ge (fun t => l.not_ge (least t))

theorem Chart.grows (e : Chart T) : wt 5 T < wt 4 T := (R5ZChainBill.grows e.below.2).trans_eq e.value

theorem full (h : Order.IsSuccLimit α) : rho (left 0) ≤ α ↔
    ∀ T, Chart T → wt 5 T < α → wt 4 T < α := by
  constructor
  · exact fun l T c _ => c.below.1.trans_le l
  intro k;apply least
  apply normal.mem_lowerBounds_upperBounds_of_isSuccLimit h
  rintro _ ⟨β,e,rfl⟩
  rcases lt_or_ge β (rho (left 0)) with u|u
  · obtain ⟨T,t,rfl⟩ := chart_range.mpr u
    exact t.value.trans_le (k _ t e).le
  rw [outside_value u];exact (show β < α from e).le

theorem full_high (h : Order.IsSuccLimit α) : rho (left 0) ≤ α ↔
    ∀ T, Chart T → ∀ p, T.n = p+1 → T.Peak p (bare 4 1) 4 → wt 5 (T.take p) < α → wt 4 T < α := by
  constructor
  · exact fun l T c _ _ _ _ => c.below.1.trans_le l
  intro k
  apply (full h).mpr;intro T c m
  rcases lt_or_ge (Order.succ (wt 5 T)) (rho (left 0)) with l|l
  · obtain ⟨U,u,b⟩ := chart_range.mpr l
    obtain ⟨p,w,q,g,_⟩ := high u b
    have e := strict (Order.lt_succ (wt 5 T))
    rw [c.value,← b,u.value] at e
    exact e.trans (k U u p w q (g.trans_lt m))
  exact c.below.1.trans (l.trans_lt (h.succ_lt m))
end R5ZChainBill
