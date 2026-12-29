import YNext.TreeAlign

namespace YNext.TreeBook
open OmegaY
open scoped Classical

/-- Greatest incoming source, at the given leaf. -/
structure MaxIn (F : Frame) (s : Row) (x y : ℕ) : Prop where
  edge : F.arrow s x y
  greatest : ∀ ⦃z⦄, F.arrow s z y → z ≤ x

def NoIn (F : Frame) (s : Row) (y : ℕ) : Prop := ∀ x, ¬ F.arrow s x y

variable {F G : Frame} {s t : Row} {x y z : ℕ}

theorem MaxIn.unique (p : MaxIn F s x y) (q : MaxIn F s z y) : x = z :=
  le_antisymm (q.greatest p.edge) (p.greatest q.edge)

theorem MaxIn.congr (h : ∀ z, F.arrow s z y ↔ G.arrow t z y) :
    MaxIn F s x y ↔ MaxIn G t x y :=
  ⟨fun p => ⟨(h _).mp p.edge, fun _ e => p.greatest ((h _).mpr e)⟩,
   fun p => ⟨(h _).mpr p.edge, fun _ e => p.greatest ((h _).mp e)⟩⟩

theorem NoIn.congr (h : ∀ z, F.arrow s z y ↔ G.arrow t z y) :
    NoIn F s y ↔ NoIn G t y := by
  unfold NoIn
  exact forall_congr' fun z => not_congr (h z)

theorem Frame.Ordered.parent_cases (o : F.Ordered) (s : Row) (y : ℕ) :
    NoIn F s y ∨ ∃ x, MaxIn F s x y := by
  let S := (Finset.range y).filter fun x => F.arrow s x y
  have mem (x) : x ∈ S ↔ F.arrow s x y :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
     fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (o.shape h).1,h⟩⟩
  by_cases e : S.Nonempty
  · exact .inr ⟨S.max' e, (mem _).mp (S.max'_mem e),
      fun z h => S.le_max' z ((mem _).mpr h)⟩
  exact .inl fun x h => e ⟨x,(mem x).mpr h⟩

theorem MaxIn.factor (p : MaxIn F s x y) (o : F.Ordered) (e : F.arrow s z y) :
    z = x ∨ F.arrow s z x := by
  rcases (p.greatest e).eq_or_lt with q|q
  · exact .inl q
  exact .inr (o.common e p.edge q (.prior le_rfl)).1

theorem Frame.Ordered.parent_path (o : F.Ordered) :
    F.arrow s x y ↔ Relation.TransGen (MaxIn F s) x y := by
  constructor
  · induction y using Nat.strong_induction_on with
    | h y ih =>
      intro e
      rcases o.parent_cases s y with n|⟨z,p⟩
      · exact (n x e).elim
      rcases p.factor o e with rfl|q
      · exact .single p
      exact .tail (ih z (o.shape p.edge).1 q) p
  intro h
  induction h with
  | single p => exact p.edge
  | tail _ p ih => exact o.chain ih p.edge

end YNext.TreeBook
