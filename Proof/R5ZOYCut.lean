import R5ZOYProjection

/-! §8.3、§10.5。最高件纯口的整段恢复和跨本名的两次截止。 -/
namespace R5Z.OY
noncomputable section
namespace Projection
variable {α : Type} [LinearOrder α] [OrderBot α] {K J : α}
  {u : Slot α} {D T X : List (Slot α)} {m n d : ℕ} {a : Letter α} {P : List (Letter α)}

theorem cutTail_ge (K : α) (D : List (Slot α)) : D ≤ cutTail K D := by
  induction D with
  | nil => exact le_rfl
  | cons u D ih =>
    rw [cutTail,consLe]
    split
    · left
      unfold bill
      refine Prod.Lex.lt_iff.mpr (.inr ⟨rfl,?_⟩)
      change (ofLex u).2 < up K (ofLex u).2
      rw [up,if_pos (by assumption)]
      exact Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_self _))
    rename_i p
    right
    exact ⟨by simp [bill,mark,up,p],ih⟩

theorem cutTail_compose (k : ⊥ < K) (e : K ≤ J) (D : List (Slot α)) :
    cutTail K (cutTail J D) = cutTail K D := by
  induction D with
  | nil => rfl
  | cons u D ih =>
    rw [cutTail,cutTail]
    conv => rhs; rw [cutTail]
    by_cases t : hit J (ofLex u).2
    · have y : hit K (ofLex u).2 := e.trans t
      simp [t,y,bill,mark,up,pureFee]
      simp [hit,k.not_ge,cutTail]
    have y : bill J u = u := by simp [bill,mark,up,t]
    rw [y,if_neg t,ih]

/-- `D` 中每个带父件都只用早名。 -/
def Early (K : α) (D : List (Slot α)) : Prop := ∀ u ∈ D, ¬ hit K (ofLex u).2

theorem cutTail_append (e : Early K D) (X : List (Slot α)) :
    cutTail K (D ++ X) = D ++ cutTail K X := by
  induction D with
  | nil => rfl
  | cons u D ih =>
    have t := e u List.mem_cons_self
    have z : bill K u = u := by simp [bill,mark,up,t]
    rw [List.cons_append,cutTail,z,if_neg t,ih (fun _ v => e _ (List.mem_cons_of_mem _ v))]
    rfl

def lowFee (n : ℕ) (K : α) : Letter α := toLex (n,K)

theorem cutTail_window (k : ⊥ < K) (e : Early K D)
    (lo : D ++ [mark m (lowFee n K)] ≤ X)
    (hi : X ≤ D ++ [mark m (pureFee (n+1))]) :
    cutTail K X = D ++ [mark m (pureFee (n+1))] := by
  have a := cutTail_mono K lo
  have b := cutTail_mono K hi
  have v : ¬ hit K (pureFee (n+1)) := k.not_ge
  rw [cutTail_append e] at a b
  have h : cutTail K [mark m (lowFee n K)] = [mark m (pureFee (n+1))] := by
    simp [cutTail,bill,up,mark,lowFee,hit]
  have g : cutTail K [mark m (pureFee (n+1))] = [mark m (pureFee (n+1))] := by
    simp [cutTail,bill,up,mark,v]
  rw [h] at a
  rw [g] at b
  exact le_antisymm b a

theorem project_one (v : ¬ hit K a) (u : a ≤ pureFee d) (m : ℕ) (T : List (Slot α)) :
    project K P d m (credit P [a]) T = mark m a :: cutTail K T := by
  have lt : P < credit P [a] := by simpa using credit_strict P (List.nil_lt_cons a [])
  have y : [a] ≤ [pureFee d] := consLe.mpr
    (u.eq_or_lt.elim (fun e => .inr ⟨e,le_rfl⟩) Or.inl)
  rw [project,if_neg lt.not_ge,if_neg ((credit_strict P).monotone y).not_gt,debit_credit,
    middle,if_pos ⟨rfl,v⟩]

/-- §8.3 有余笔的首子允许最后一件浮动，投影逐槽复原。 -/
theorem project_window (k : ⊥ < K) (v : ¬ hit K a) (u : a ≤ pureFee d)
    (e : Early K D) (lo : D ++ [mark m (lowFee n K)] ≤ X)
    (hi : X ≤ D ++ [mark m (pureFee (n+1))]) (q : ℕ) :
    project K P d q (credit P [a]) X = mark q a :: (D ++ [mark m (pureFee (n+1))]) := by
  rw [project_one v u,cutTail_window k e lo hi]

/-- 两端都在旧名截止不足以推出左边在新名、右边在旧名的所需弱号。 -/
theorem unequal_cuts (k : ⊥ < K) (e : K < J) (n m : ℕ) :
    let A := [mark m (lowFee n K)]
    let B := [mark m (pureFee (α := α) (n+1))]
    cutTail K A = cutTail K B ∧ cutTail J A < cutTail K B := by
  have v : ¬ hit K (pureFee (n+1)) := k.not_ge
  have u : ¬ hit J (lowFee n K) := e.not_ge
  have y : cutTail K [mark m (lowFee n K)] = [mark m (pureFee (n+1))] := by
    simp [cutTail,bill,up,mark,lowFee,hit]
  have w : cutTail J [mark m (lowFee n K)] = [mark m (lowFee n K)] := by
    simp [cutTail,bill,up,mark,u]
  have z : cutTail K [mark m (pureFee (n+1))] = [mark m (pureFee (n+1))] := by
    simp [cutTail,bill,up,mark,v]
  dsimp only
  rw [y,z,w]
  exact ⟨rfl,List.Lex.rel (mark_strict m (Prod.Lex.left _ _ (Nat.lt_succ_self n)))⟩

end Projection
end
end R5Z.OY
