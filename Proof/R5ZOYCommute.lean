import R5ZOYCut
import R5ZOYAllocate

/-! §7.3 程序先截原清单与正文先归约实串的对应，逐个真正同父组比较。 -/
namespace R5Z.OY
noncomputable section
namespace Projection
variable {α : Type} [LinearOrder α] [OrderBot α] {K : α} {a b : Letter α}
  {P Y : List (Letter α)} {m : ℕ}

theorem early_gap (v : ¬ hit K b) (h : hit K a) (e : a ≤ b) : up K a ≤ b := by
  rcases Prod.Lex.le_iff.mp e with z|⟨_,t⟩
  · rw [up,if_pos h]
    exact Prod.Lex.le_iff.mpr ((Nat.succ_le_of_lt z).eq_or_lt.elim
      (fun u => .inr ⟨u,bot_le⟩) Or.inl)
  exact (v (le_trans h t)).elim

omit [OrderBot α] in
theorem early_reduce (e : Early K (P.map (mark m))) : Early K ((reduce P).map (mark m)) := by
  intro u t
  obtain ⟨g,w,rfl⟩ := List.mem_map.mp t
  apply e
  apply List.mem_map_of_mem
  clear e t
  induction P with
  | nil => exact w
  | cons a P ih =>
    rw [reduce] at w
    rcases credit_mem w with h|h
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
    exact List.mem_cons_of_mem _ (ih h)

theorem early_credit (e : Early K (P.map (mark m))) (h : hit K a) :
    cutTail K ((credit P (a :: Y)).map (mark m)) = (credit P [up K a]).map (mark m) := by
  induction P with
  | nil => simp [cutTail,bill,mark,h]
  | cons b P ih =>
    have v : ¬ hit K b := e (mark m b) (by simp)
    by_cases t : b < a
    · have w := t.trans_le (up_ge K a)
      simp [credit,t,w,cutTail,bill,mark,h]
    have z := (early_gap v h (le_of_not_gt t)).not_gt
    have f : Early K (P.map (mark m)) := fun u y => e u (by simp [y])
    have g : Early K [mark m b] := by simpa [Early,mark] using v
    rw [credit,if_neg t,credit,if_neg z,List.map_cons,List.map_cons]
    exact (cutTail_append g _).trans (congrArg (List.cons _) (ih f))

/-- 第一笔命中以后，同父没有更大的字，故该笔在归约中存留。 -/
theorem cut_reduce (e : Early K (P.map (mark m))) (h : hit K a)
    (s : ∀ c ∈ Y, c ≤ a) :
    cutTail K ((reduce (P ++ a :: Y)).map (mark m)) =
      (reduce (P ++ [up K a])).map (mark m) := by
  have u : ∀ c ∈ reduce Y, c ≤ a := by
    intro c z
    induction Y with
    | nil => exact s _ z
    | cons b Y ih =>
      rw [reduce] at z
      rcases credit_mem z with v|v
      · exact s c (List.mem_cons.mpr (.inl (List.mem_singleton.mp v)))
      exact ih (fun t w => s t (List.mem_cons_of_mem _ w)) v
  rw [reduce_split,reduce,credit_single u,reduce_split,reduce_fixed (X := [up K a]) (by simp [Desc])]
  exact early_credit (early_reduce e) h

/-- 在未归约串上先触界，直接给出本父应留的最后一笔。 -/
theorem cut_raw (e : Early K (P.map (mark m))) (h : hit K a) (D : List (Slot α)) :
    cutTail K (P.map (mark m) ++ mark m a :: D) = (P ++ [up K a]).map (mark m) := by
  rw [cutTail_append e,List.map_append]
  simp [cutTail,bill,mark,h]

/-- 没有首件存留条件时，先截会错误地改变本父的实付。 -/
theorem erased_hit (k : ⊥ < K) (m n : ℕ) :
    let a := lowFee n K
    let b := pureFee (α := α) (n+2)
    cutTail K [mark m a,mark m b] < cutTail K ((reduce [a,b]).map (mark m)) := by
  dsimp only
  have h : hit K (lowFee n K) := le_rfl
  have e : lowFee n K < pureFee (n+2) := Prod.Lex.left _ _ (by omega)
  have v : ¬ hit K (pureFee (n+2)) := k.not_ge
  have d : reduce [lowFee n K,pureFee (n+2)] = [pureFee (n+2)] := by simp [reduce,credit,e]
  rw [d]
  simp [cutTail,bill,mark,up,h,v]
  exact List.Lex.rel (mark_strict m (Prod.Lex.left _ _ (Nat.lt_succ_self _)))

end Projection
end
end R5Z.OY
