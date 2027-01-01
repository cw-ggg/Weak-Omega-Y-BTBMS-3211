import R5ZHistoryPull
/-! `history` 选择不超过 Q 的最后一次真动作，不能换成全表末态。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
abbrev Log := List (List Key × Forest)
variable {x : ℕ} {A P B W : Stack} {D H F : Forest} {s Q t : List Key} {c v : Column} {L : Log}

inductive Schedule (A : Stack) (c : Column) : Forest → Log → Forest → Prop where
  | nil {D : Forest} : Schedule A c D [] D
  | more {s : List Key} {D F H : Forest} {L : Log} : Pull A c s D F → (∀ e ∈ L, s < e.1) → Schedule A c F L H →
      Schedule A c D ((s,F)::L) H

theorem Schedule.undo (u : Schedule A c D L H) : Undoes A.length D L := by
  induction u with
  | nil => exact .nil
  | more k _ _ ih => exact .more k.undo ih

theorem Schedule.early (u : Schedule A c D L H) : ∀ e ∈ L, Early A.length e.1 := by
  induction u with
  | nil => simp
  | more k _ _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact k.early
    exact ih _ m

theorem history_skip (D F : Forest) (L : Log) (l : Q < s) (e : ∀ a ∈ L, s < a.1) :
    history D ((s,F)::L) Q = D := by
  have y : (((s,F)::L).filter (fun a => decide (a.1 ≤ Q))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a m
    rw [decide_eq_true_eq]
    rcases List.mem_cons.mp m with rfl|m
    · exact l.not_ge
    exact (l.trans (e _ m)).not_ge
  rw [history,y];rfl

theorem history_take (D F : Forest) (L : Log) (l : s ≤ Q) :
    history D ((s,F)::L) Q = history F L Q := by
  rw [history,history,List.filter_cons,if_pos (decide_eq_true l)]
  cases e : L.filter (fun a => decide (a.1 ≤ Q)) with
  | nil => rfl
  | cons a L => rw [List.getLast?_cons_cons,List.getLast?_cons];rfl

theorem Schedule.between (u : Schedule A c D L H) (Q : List Key) :
    D ≤ history D L Q ∧ history D L Q ≤ H := by
  refine ⟨u.undo.bound Q,?_⟩
  induction u with
  | nil => exact le_rfl
  | @more s D F H L k b r ih =>
    rcases lt_or_ge Q s with l|l
    · rw [history_skip D F L l b]
      exact k.undo.grow.le.trans ((r.undo.bound _).trans ih)
    rw [history_take D F L l];exact ih

theorem Schedule.mono (u : Schedule A c D L H) : Monotone (history D L) := by
  intro Q t qt
  induction u with
  | nil => exact le_rfl
  | @more s D F H L k b r ih =>
    rcases lt_or_ge Q s with l|l
    · rw [history_skip D F L l b]
      exact (Schedule.more k b r).undo.bound t
    rw [history_take D F L l, history_take D F L (l.trans qt)]
    exact ih

/-- 若冻结后还有真动作，第一道这样的门的实首列已经在冻结时点出现。 -/
theorem Schedule.first_future (u : Schedule A c D L H) (Q : List Key) :
    history D L Q = H ∨ ∃ s F, Q < s ∧ Pull A c s (history D L Q) F := by
  induction u with
  | nil => exact .inl rfl
  | @more s D F H L k b _ ih =>
    rcases lt_or_ge Q s with l|l
    · rw [history_skip D F L l b];exact .inr ⟨s,F,l,k⟩
    rw [history_take D F L l];exact ih

theorem Schedule.freeze (u : Schedule A c D L H) (p : FirstPay A.length H Q) :
    FirstPay A.length (history D L Q) Q := by
  rcases u.first_future Q with e|⟨s,F,l,k⟩
  · rw [e];exact p
  obtain ⟨v,R,r,t⟩ := k.before
  exact ⟨v,R,r,t.weaken l.le⟩

theorem Schedule.strict (u : Schedule A c D L H) (p : ∃ t, Q < t ∧ FirstPay A.length H t) :
    ∃ t, Q < t ∧ FirstPay A.length (history D L Q) t := by
  rcases u.first_future Q with e|⟨s,F,l,k⟩
  · rw [e];exact p
  exact ⟨s,l,k.before⟩

end R5Z.History
