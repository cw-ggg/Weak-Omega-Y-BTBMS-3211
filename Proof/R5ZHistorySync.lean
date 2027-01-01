import R5ZHistoryProjection
/-! 两端使用同一候选清单时的精确滤过式。只对 `port` 测试，首次纯口另办。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w i : ℕ} {S : Stack} {c : Column} {Q s : List Key}
    {D H F V E G J : Forest} {L : Log}

theorem exact_port (n : Noninc (tokens (priceRow S.length c))) (e : Exit S c i x)
    (g : Noninc s) (er : Early x s) :
    port (priceRow S.length c) s = true ↔
      due (priceRow S.length c) i < s ∧ port (PhysBT.read S x) s = true := by
  constructor
  · intro a
    obtain ⟨l,h,_⟩ := port_after n e g er a
    exact ⟨l,h⟩
  rintro ⟨l,h⟩
  exact (port_match _ _ (cutQuery_noninc _ _) g l (exit_rest e)).trans h

theorem same_ports (n : Noninc (tokens (priceRow S.length c))) (e : Exit S c i x)
    (K : List (List Key)) (u : ∀ s ∈ K, Noninc s ∧ Early x s) :
    K.filter (port (priceRow S.length c)) =
      (K.filter (port (PhysBT.read S x))).filter (fun s => decide (due (priceRow S.length c) i < s)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro s m
  have y := exact_port n e (u s m).1 (u s m).2
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq]
  exact y

theorem Schedule.gates (h : Schedule S c D L H) :
    ∀ k ∈ L, Noninc k.1 ∧ port (priceRow S.length c) k.1 = true := by
  induction h with
  | nil => simp
  | more a _ _ ih =>
    intro k m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨a.noninc,a.gate⟩
    exact ih _ m

theorem Schedule.shared (h : Schedule S c D L H) (n : Noninc (tokens (priceRow S.length c)))
    (e : Exit S c i x) : ∀ k ∈ L, Early x k.1 →
    due (priceRow S.length c) i < k.1 ∧ port (PhysBT.read S x) k.1 = true ∧
      rest (priceRow S.length c) k.1 = rest (PhysBT.read S x) k.1 := by
  intro k m er
  obtain ⟨a,g⟩ := h.gates _ m
  exact port_after n e a er g

theorem Schedule.gaps (h : Schedule S c D L H) (n : Noninc (tokens (priceRow S.length c)))
    (e : Exit S c i x) (m : (Q,F) ∈ L) (l : Q ≤ due (priceRow S.length c) i)
    (early : Early x Q) : False := by
  exact (h.shared n e _ m early).1.not_ge l

theorem Schedule.aligned (h : Schedule S c D L H) (n : Noninc (tokens (priceRow S.length c)))
    (e : Exit S c i x) (early : ∀ k ∈ L, Early x k.1) : history D L (due (priceRow S.length c) i) = D :=
  zero_after D (fun _ m => (h.shared n e _ m (early _ m)).1)

end R5Z.History
