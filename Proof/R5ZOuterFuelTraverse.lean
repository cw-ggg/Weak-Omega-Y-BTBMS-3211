import R5ZOuterFuelCore

namespace R5ZOuterFuel
open R5Z.Cantor
variable {α β H J : Type} {g : ℕ → α → Option β} {f : α → Option β}

/-- 原有表达式的递归深度 k 固定，n 只控制叶回调。 -/
theorem Approximates.form (a : Approximates g f) (k : ℕ) :
    Approximates (fun n => run (g n) k) (run f k) := by
  induction k with
  | zero => exact pointwise fun _ => constant none
  | succ k ih =>
    apply pointwise
    intro t
    cases t with
    | zero => exact constant (some Form.zero)
    | atom x => exact (a.atInput x).map Form.atom
    | more l r =>
      simp only [next,visit,Option.bind_eq_bind]
      apply (ih.atInput l).bind
      intro x
      apply (ih.atInput r).bind
      intro y
      exact constant (some (Form.more x y))

/-- changeNames 写回原预算，结果中只有深度证明可由证明无关性消去。 -/
theorem changed {s : Sized α} {t : Sized β} : changeNames f s = some t ↔
    run f s.budget s.term = some t.term ∧ s.budget = t.budget := by
  unfold changeNames
  cases t
  split <;> rename_i e <;> simp [e]

theorem Approximates.change (a : Approximates g f) (s : Sized α) :
    AtBudget (fun n => changeNames (g n) s) (changeNames f s) where
  graph t := by
    simp only [changed,(a.form s.budget).graph,exists_and_right]
  grow h _ e := by
    obtain ⟨u,v⟩ := changed.mp e
    exact changed.mpr ⟨(a.form s.budget).grow _ _ h _ _ u,v⟩

theorem Approximates.move (a : Approximates g f) (C : Codec α) (D : Codec β) :
    Approximates (fun n => C.move D (g n)) (C.move D f) :=
  pointwise fun x => (a.change (C.read x)).map D.write

/-- 字母树上头和低尾可各有回调，预算共同增加。 -/
theorem tree {h : ℕ → H → Option J} {j : H → Option J}
    (b : Approximates h j) (a : Approximates g f) (k : ℕ) :
    Approximates (fun n => Named.mapAt (h n) (g n) k) (Named.mapAt j f k) := by
  induction k with
  | zero => exact pointwise fun _ => constant none
  | succ k ih =>
    apply pointwise
    intro t
    cases t with
    | tail x => exact (a.atInput x).map Named.tail
    | node d l r =>
      change AtBudget (fun n => Named.mapStep (h n) (g n) (Named.mapAt (h n) (g n) k) (.node d l r))
        (Named.mapStep j f (Named.mapAt j f k) (.node d l r))
      simp only [Named.mapStep,Option.bind_eq_bind]
      apply (b.atInput d).bind
      intro y
      apply (ih.atInput l).bind
      intro u
      apply (ih.atInput r).bind
      intro v
      exact constant (some (Named.node y u v))

end R5ZOuterFuel
