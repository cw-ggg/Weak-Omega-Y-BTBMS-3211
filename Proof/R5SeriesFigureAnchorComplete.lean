import R5SeriesFigureAnchorParse

/-! 覆盖任意有限深度。由指标对应的唯一性可知多种读法的返回值一致。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Reader
variable {α : Type} [DecidableEq α] {K j r i n : ℕ} {p q t : Data} {δ : Bool} {s : α}
    {v : Reader α} {f : α → Option Data}

theorem known (a : Piece K δ p) (b : v.parse K n δ (v.key p) ≠ none) :
    v.parse K n δ (v.key p) = some p := by
  obtain ⟨q,e⟩ := Option.ne_none_iff_exists'.mp b
  obtain ⟨c,h⟩ := v.sound _ _ _ e
  rw [e,v.unique c a h]

theorem initial (a : Piece K δ p) (b : v.basic K δ (v.key p) ≠ none) :
    v.parse K n δ (v.key p) = some p := by
  apply known a
  cases n with
  | zero => exact b
  | succ n =>
    change v.phase K _ δ (v.key p) ≠ none
    exact fun t => b (missed.mp t).1

theorem load (v : Reader α) (a : Roof K j r p) (g : 0 < r) (d : Piece K true q) (l : q.2 < p.2)
    (w : f (v.key q) = some q) : v.enter K f (v.key (pack j r p q)) = some (pack j r p q) := by
  obtain ⟨i,b,e,_⟩ := v.read a g d.short.1 l
  have h := (verified _ _).mpr ⟨_,_,a,g⟩
  simp [enter,i,b,e,w,h,a.good.tier.1,a.public.1,l]

theorem complete (v : Reader α) (a : Piece K δ p) (w : v.size (v.key p) ≤ n) :
    v.parse K n δ (v.key p) = some p := by
  induction a generalizing n with
  | @good p δ g =>
    apply initial (.good g)
    have h := (v.base_eq (v.key p) p).mpr ⟨⟨_,g⟩,rfl⟩
    intro t;have u := (missed.mp t).1
    simp [filter,h,g.tier.1] at u
  | unit =>
    apply initial .unit
    intro t;have u := (missed.mp t).2
    simp at u
  | @block p b =>
    apply initial (.block b)
    have h := (v.block_eq (v.key p) p).mpr ⟨⟨_,b⟩,rfl⟩
    intro t;have u := (missed.mp t).2
    simp [filter,h,Option.filter,b.inner.tier] at u;split at u <;> contradiction
  | @succ p a ih =>
    obtain ⟨t,e⟩ := v.small p
    cases n with
    | zero => omega
    | succ n =>
      apply known (.succ a)
      intro y
      change v.phase K (v.parse K n true) true (v.key (bump p)) = none at y
      have z := (missed.mp (missed.mp y).2).1
      have d := ih (by omega : v.size (v.key p) ≤ n)
      change v.more (v.parse K n true) true (v.key (bump p)) = none at z
      simp [more,v.check,e,d] at z
  | @port j r p q δ b g d l ih =>
    have size := (v.read b g d.short.1 l).2.2.2
    have pos := b.wide
    cases n with
    | zero => omega
    | succ n =>
      apply known (.port b g d l)
      intro y
      change v.phase K (v.parse K n true) δ (v.key (pack j r p q)) = none at y
      have z := (missed.mp (missed.mp y).2).2
      have t := v.load b g d l (ih (by omega : v.size (v.key q) ≤ n))
      exact Option.some_ne_none _ (t.symm.trans z)

theorem graph (v : Reader α) (s : α) (p : Data) :
    v.run s = some p ↔ (∃ K, Piece K false p) ∧ v.key p = s := by
  constructor
  · intro h;obtain ⟨b,e⟩ := v.sound _ _ _ h;exact ⟨⟨_,b⟩,e⟩
  rintro ⟨⟨K,a⟩,rfl⟩;rw [run,v.layer a];exact v.complete a le_rfl

theorem inner_graph (v : Reader α) (K : ℕ) (s : α) (p : Data) :
    v.parse K (v.size s) true s = some p ↔ Piece K true p ∧ v.key p = s := by
  refine ⟨v.sound _ _ _,?_⟩
  rintro ⟨a,rfl⟩;exact v.complete a le_rfl

end R5Series.Figure.Gate.Reader
