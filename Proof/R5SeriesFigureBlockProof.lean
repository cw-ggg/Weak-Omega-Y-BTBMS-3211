import R5SeriesFigureBlocks

/-! 混合嵌套语法的双向识别。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Series.Figure.Nest.Board
variable {α : Type} [DecidableEq α] {K j i m n : ℕ} {δ τ : Bool} {p q : Data} {r : Board α} {s : α}

def Correct (r : Board α) (δ : Bool) (f : α → Option Data) :=
  ∀ {s p}, f s = some p → (∃ K, Block K δ p) ∧ r.key p = s

theorem slot_sound {f : α → Option Data} (h : r.Correct true f)
    (e : r.slot δ f s (j,τ) = some p) : (∃ K, Block K δ p) ∧ r.key p = s := by
  simp only [slot] at e
  split at e
  case isFalse => contradiction
  rename_i w
  cases a : r.head τ s j with
  | none => simp [a] at e
  | some v =>
    simp only [a,bind,Option.bind_some] at e
    cases b : f (r.rest j s) with
    | none => simp [b] at e
    | some t =>
      simp only [b,Option.bind_some] at e
      split at e
      case isFalse => contradiction
      rename_i z
      split at e
      case isFalse => contradiction
      rename_i d
      rw [← Option.some.inj e]
      obtain ⟨⟨k,o⟩,_⟩ := h b
      have u := head_sound a
      rw [z.1,o.inner.tier] at u
      exact ⟨⟨_,u.attach w o z.2⟩,d⟩

theorem sound (r : Board α) (n : ℕ) (δ : Bool) : r.Correct δ (r.parse n δ) := by
  induction n generalizing δ with
  | zero => exact fun h => leaf_sound h
  | succ n ih =>
    intro s p e
    rw [succ,stage] at e
    cases a : r.leaf δ s with
    | none =>
      rw [a] at e
      obtain ⟨_,⟨j,τ⟩,_,_,u,_⟩ := List.findSome?_eq_some_iff.mp e
      exact slot_sound (ih true) u
    | some q =>
      rw [a] at e;exact leaf_sound (a.trans e)

theorem known (h : Block K δ p) (e : r.parse n δ (r.key p) ≠ none) :
    r.parse n δ (r.key p) = some p := by
  obtain ⟨q,g⟩ := Option.ne_none_iff_exists'.mp e
  obtain ⟨⟨_,a⟩,t⟩ := r.sound n δ g
  rw [g,r.unique a h t]

theorem initial (h : Block K δ p) (e : r.leaf δ (r.key p) ≠ none) :
    r.parse n δ (r.key p) = some p := by
  apply known h
  cases n with
  | zero => exact e
  | succ n =>
    obtain ⟨q,a⟩ := Option.ne_none_iff_exists'.mp e
    rw [succ,stage,a];exact Option.some_ne_none _

theorem slot_eq (b : Axis K τ j p) (u : τ = false ∨ δ = true)
    (h : Block K true q) (l : q.2 < p.2) (f : r.parse n true (r.key q) = some q) :
    r.slot δ (r.parse n true) (r.key (place τ j p q)) (j,τ) = some (place τ j p q) := by
  simp [slot,u,r.head_eq b h l,r.recover b h.inner,f,b.inner.tier,h.inner.tier,l]

theorem axis_eq (b : Axis K τ j p) (u : τ = false ∨ δ = true) (h : Block K true q) (l : q.2 < p.2)
    (ih : ∀ {n}, r.size (r.key q) ≤ n → r.parse n true (r.key q) = some q)
    (w : r.size (r.key (place τ j p q)) ≤ n) :
    r.parse n δ (r.key (place τ j p q)) = some (place τ j p q) := by
  have z := b.wide
  have t := r.positive h.inner
  have d := r.larger b h.inner
  cases n with
  | zero => omega
  | succ n =>
    have f := slot_eq b u h l (ih (show r.size (r.key q) ≤ n by omega))
    apply known (b.attach u h l)
    rw [succ,stage]
    cases r.leaf δ (r.key (place τ j p q)) with
    | some y => exact Option.some_ne_none _
    | none =>
      intro e
      have m : (j,τ) ∈ spots (r.size (r.key (place τ j p q))) := by
        apply List.mem_flatMap.mpr
        exact ⟨j,List.mem_range.mpr (by omega),by cases τ <;> simp⟩
      have g := List.findSome?_eq_none_iff.mp e _ m
      rw [f] at g;contradiction

theorem complete (r : Board α) (h : Block K δ p) (w : r.size (r.key p) ≤ n) :
    r.parse n δ (r.key p) = some p := by
  induction h generalizing n with
  | @figure δ p a =>
    apply initial (.figure a)
    have y := (r.graph (r.key p) p).mpr ⟨⟨K,a⟩,rfl⟩
    simp only [leaf,y];split_ifs <;> simp
  | @row δ m =>
    apply initial (.row m)
    rw [leaf,r.tag (Block.row (K:=K) (δ:=δ) m)]
    have y : r.size (r.key (Power.row K m)) - r.size (r.key (Power.row K 0)) = m := by
      rw [r.rows];omega
    simp only [y,if_true];split <;> simp
  | @cap δ =>
    apply initial .cap
    simp only [leaf,r.tag (Block.cap (K:=K) (δ:=δ)),if_true];split_ifs <;> simp
  | ground =>
    apply initial .ground
    simp only [leaf,r.tag (Block.ground (K:=K)),and_self,if_true];simp
  | @raise m q t l ih => exact axis_eq (.base m) (.inr rfl) t l ih w
  | attach b r t l ih => exact axis_eq (.site b r) (.inl rfl) t l ih w

theorem run_graph (r : Board α) (s : α) (p : Data) :
    r.run s = some p ↔ (∃ K, Block K false p) ∧ r.key p = s := by
  refine ⟨r.sound _ _,?_⟩
  rintro ⟨⟨K,h⟩,rfl⟩
  exact r.complete h le_rfl

end R5Series.Figure.Nest.Board
