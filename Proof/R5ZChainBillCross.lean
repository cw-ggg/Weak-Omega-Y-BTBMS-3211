import R5ZChainBillFixed

/-! 首次严格超过 C 的第五列输入只能为后继，此后不再重新选择弱表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {T : Table} {i p : ℕ} {α : Ordinal.{0}}

def Hit := ∃ T, Chart T ∧ wt 4 T = R C

theorem first_cross (b : R C < rho (left 0)) :
    ∃ α, Order.succ α < R C ∧ convert α ≤ R C ∧ R C < convert (Order.succ α) ∧
      ∀ β, β < α → convert β < R C := by
  let s : Set Ordinal.{0} := {γ | R C < convert γ}
  obtain ⟨a,w,u⟩ := Ordinal.lt_wf.has_min s ⟨_,grows b⟩
  change R C < convert a at w
  have d (δ) (l : δ < a) : convert δ ≤ R C := le_of_not_gt (fun t => u δ t l)
  have m : a ≤ R C := le_of_not_gt (u _ (grows b))
  rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨α,rfl⟩|l
  · rw [start_value] at w;exact (w.asymm knownC.1).elim
  · have v := d α (Order.lt_succ _)
    exact ⟨α,Payment.successor ((Order.lt_succ _).trans_le m),v,w,fun _ t => (strict t).trans_le v⟩
  exact (w.not_ge (normal.mem_lowerBounds_upperBounds_of_isSuccLimit l
    (by rintro _ ⟨δ,t,rfl⟩;exact d δ t))).elim

theorem high_cross (b : R C < rho (left 0)) (no : ¬ Hit) :
    ∃ i T p, ∃ q : Table.Peak T p (bare 4 1) 4, place i T ∧ T.n = p+1 ∧
      rho (row 0 i) < R C ∧ wt 4 (term q 0) < R C ∧ R C < wt 4 T := by
  classical
  have e : ∃ i, R C < rho (row 0 i) := by
    rw [left,← Blocks.cofinal _ _ (by decide),Ordinal.lt_iSup_iff] at b;exact b
  have k := Nat.find_spec e
  have z : Nat.find e ≠ 0 := by
    intro h;rw [h,Zero.row_zero] at k;exact k.asymm R5ZChainNested.result
  obtain ⟨i,u⟩ := Nat.exists_eq_succ_of_ne_zero z
  rw [u,← next] at k
  have low : rho (row 0 i) < R C := by
    refine (le_of_not_gt (Nat.find_min e (by omega : i < Nat.find e))).lt_of_ne ?_
    intro m;exact no ⟨_,⟨_,last_row i⟩,(Segment.cut 0 _).2.1.trans m⟩
  obtain ⟨α,_,v,a,_⟩ := first_cross b
  have m : Order.succ α ≤ wt 5 (Blocks.B 0 (i+1)) := by
    rw [lower_exact,Order.succ_le_iff];exact strict.lt_iff_lt.mp (v.trans_lt k)
  obtain ⟨T,t,r⟩ := Segment.descend m
  have c : Chart T := ⟨i,t⟩
  obtain ⟨p,w,q,y,g⟩ := high c r
  rw [← y,g.value] at v
  exact ⟨_,_,_,q,t,w,low,by rw [term_zero];exact v.lt_of_ne (fun z => no ⟨_,g,z⟩),
    by rw [← c.value,r];exact a⟩
end R5ZChainBill
