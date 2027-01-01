import R5ZHistoryBudget
/-! (6.8) 同层末列的完整分类。闭合下限用入场表，实首费与上限用本根出口表。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x i j : ℕ} {A S : Stack} {D H E : Forest} {Q : List Key} {c u : Column} {L : Log}
    {z o : ColAddr}

def Pending (x : ℕ) (S : Stack) (c : Column) (i : ℕ) :=
  ∃ j, mark (PhysBT.read S x) = some j ∧ due (PhysBT.read S x) j = due (priceRow S.length c) i ∧
    c = headColumn x S.length (S[x]?.getD []) (due (PhysBT.read S x) j) ∧
    Cleared (priceRow S.length c) (due (PhysBT.read S x) j) ∧
    port (priceRow S.length c) (due (PhysBT.read S x) j) = false ∧ two < due (PhysBT.read S x) j

theorem cap_use (a : ActualCap x u H) (v : FirstPay x H Q) (m : mark (priceRow x u) = some j) :
    Q ≤ due (priceRow x u) j := by
  obtain ⟨_,_,e,U,b,l⟩ := v
  exact l.trans (a.top _ m _ _ e _ b)

theorem clear_or_pending (n : Noninc (tokens (priceRow S.length c)))
    (e : Exit S c i x) (t : Needed S c i x) (h : Covers x H S c)
    (cap : ActualCap x (S[x]?.getD []) H) :
    Cleared (PhysBT.read S x) (due (priceRow S.length c) i) ∨ Pending x S c i := by
  by_cases p : Pending x S c i
  · exact .inr p
  left
  intro j m
  apply (cap_use cap (h.exit e) m).lt_of_ne
  intro eq
  rcases t with a|⟨q,_,l,y⟩|late
  · exact p ⟨_,m,eq.symm,direct_mark n a e m eq.symm⟩
  · obtain ⟨U,k,b⟩ := h.high l y
    exact k.not_ge ((cap_use cap b m).trans_eq eq.symm)
  apply late
  change Early x (due (priceRow S.length c) i)
  rw [eq];exact due_early _

theorem no_pending (m : port (PhysBT.read S x) (due (priceRow S.length c) i) = true) :
    ¬ Pending x S c i := by
  rintro ⟨j,r,e,_⟩
  have y : hit (PhysBT.read S x) (due (PhysBT.read S x) j) := by
    have y : pos (PhysBT.read S x) (due (PhysBT.read S x) j) = j+1 := by
      apply cursor_unique (cutQuery_noninc _ _) (by rw [keys_length];exact (mark_spec r).1) le_rfl
      exact fun h => cutQuery_lt_succ _ h
    rw [hit,y];rfl
  rw [← e,port,if_pos y] at m;contradiction

/-- 仅当本位有真实补列且其欠额晚于 Q 时才要求旧根的最高上限和入场最低下限。 -/
theorem terminal (steps : Schedule A u D L H) (rd : S[A.length]?.getD [] = u)
    (well : Earlier S.length c) (n : Noninc (tokens (priceRow S.length c)))
    (e : Exit S c i A.length) (t : Needed S c i A.length) (h : Covers A.length H S c)
    (late : ∀ v, nextMin S.length c = some v → Cleared (priceRow S.length c) (due (priceRow S.length c) i) →
      ActualCap A.length u H ∧ Earlier A.length u ∧ forest (closeLevel A.length u) ≤ D) :
    PhysBT.Bound A.length D L S c i (forest (closeLevel S.length c)) ∨ Pending A.length S c i := by
  cases y : nextMin S.length c with
  | none => rw [close_eq,y];exact .inl (empty_le_D3 _)
  | some v =>
    have ⟨p,a,l,w,_⟩ := e
    have lt := (walk_le w).trans_lt l
    by_cases b : Cleared (priceRow S.length c) (due (priceRow S.length c) i)
    · obtain ⟨cap,g,k⟩ := late _ y b
      rw [← rd] at cap g k
      rcases clear_or_pending n e t h cap with z|d
      · have f := k.trans (steps.undo.bound (due (priceRow S.length c) i))
        exact .inl (same_minimum_le lt.le g (cutQuery_noninc _ _) (exit_rest e).symm z b f)
      exact .inr d
    obtain ⟨_,W,f,r⟩ := steps.freeze (h.exit e)
    left
    rw [PhysBT.Bound,PhysBT.row,f]
    exact min_at lt well r a (walk_le w) b W

end R5Z.History
