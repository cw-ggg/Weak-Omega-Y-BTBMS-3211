import R5SeriesFigureReader

/-! 识别器的成功域与步数。嵌套深度无需作为输入提供。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Series.Figure.Nest.Reader
variable {α : Type} [DecidableEq α] {K k j n : ℕ} {p q : Data} {r : Reader α} {s : α}

def Correct (r : Reader α) (f : α → Option Data) :=
  ∀ {s p}, f s = some p → (∃ K, Inside K p) ∧ r.key p = s

omit [DecidableEq α] in
theorem start (r : Reader α) : r.Correct r.read := by
  intro s p a
  obtain ⟨⟨K,h⟩,g⟩ := (r.graph _ _).mp a
  exact ⟨⟨K,.start h⟩,g⟩

theorem slot_sound {f : α → Option Data} (h : r.Correct f) (e : r.slot f s j = some p) :
    (∃ K, Inside K p) ∧ r.key p = s := by
  unfold slot at e
  cases a : r.read (r.undo s j) with
  | none => simp [a] at e
  | some w =>
    simp only [a,bind,Option.bind_some] at e
    split at e
    · next z =>
      have b : Last j w := ⟨z.1,z.2.1,z.2.2,((r.graph _ _).mp a).1⟩
      cases v : f (r.rest j s) with
      | none => simp [v] at e
      | some t =>
        simp only [v,Option.bind_some] at e
        split at e
        · next m =>
          split at e
          · next u =>
            have d := Option.some.inj e
            obtain ⟨⟨k,o⟩,_⟩ := h v
            rw [← d]
            exact ⟨⟨k,.attach b (m.1.trans o.matched.tier) o m.2⟩,u⟩
          contradiction
        contradiction
    contradiction

theorem sound (r : Reader α) (n : ℕ) : r.Correct (r.parse n) := by
  induction n with
  | zero => exact r.start
  | succ n ih =>
    intro s p e
    rw [succ,stage] at e
    cases a : r.read s with
    | none =>
      rw [a] at e
      obtain ⟨_,_,_,_,u,_⟩ := List.findSome?_eq_some_iff.mp e
      exact slot_sound ih u
    | some q =>
      rw [a] at e
      exact r.start (a.trans e)

theorem recover (h : Inside K p) (e : r.parse n (r.key p) ≠ none) :
    r.parse n (r.key p) = some p := by
  obtain ⟨q,g⟩ := Option.ne_none_iff_exists'.mp e
  obtain ⟨⟨_,a⟩,t⟩ := r.sound n g
  rw [g,r.inj a h t]

theorem slot_eq (a : Last j p) (b : tierY p.1 = K) (h : Inside K q) (l : q.2 < p.2)
    (f : r.parse n (r.key q) = some q) :
    r.slot (r.parse n) (r.key (plug j p q)) j = some (plug j p q) := by
  have y := (r.graph (r.key p) p).mpr ⟨a.path,rfl⟩
  simp [slot,r.get a h.matched,y,a.wide,a.len,Edge.lastCol_eq,a.mark,r.tail a b h.matched,f,
    b,h.matched.tier,l]

theorem complete (r : Reader α) (h : Inside K p) (w : r.size (r.key p) ≤ n) :
    r.parse n (r.key p) = some p := by
  induction h generalizing n with
  | start a =>
    have y := (r.graph (r.key _) _).mpr ⟨⟨K,a⟩,rfl⟩
    cases n with
    | zero => exact y
    | succ n => rw [succ,stage,y]
  | @attach j p q a b h l ih =>
    have z := a.wide
    have t := r.pos h.matched
    have d := r.grow a h.matched
    cases n with
    | zero => omega
    | succ n =>
      have f := slot_eq a b h l (ih (show r.size (r.key q) ≤ n by omega))
      apply recover (.attach a b h l)
      rw [succ,stage]
      cases r.read (r.key (plug j p q)) with
      | some y => exact Option.some_ne_none _
      | none =>
        intro e
        have g := List.findSome?_eq_none_iff.mp e j (List.mem_range.mpr (by omega))
        rw [f] at g;contradiction

theorem run_graph (r : Reader α) (s : α) (p : Data) :
    r.run s = some p ↔ (∃ K, Inside K p) ∧ r.key p = s := by
  refine ⟨r.sound _,?_⟩
  rintro ⟨⟨K,h⟩,rfl⟩
  exact r.complete h le_rfl

end R5Series.Figure.Nest.Reader
