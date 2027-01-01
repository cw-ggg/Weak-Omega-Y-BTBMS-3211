import R5ZHistStartBare
/-! 实例的局部闭合、宿主与栈约束。 -/
set_option autoImplicit false
namespace R5Z.HistStart.Bare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem seal_bar (A : Stack) (x n : ℕ) (T : Stack) (off : mark (priceRow A.length (bar x n)) = none)
    (h : Sealed (A ++ [bar x n]) (forest T)) : Sealed A (forest (bar x n::T)) := by
  apply seal_cons.mpr
  refine ⟨?_,?_,h⟩
  · intro v m;rw [(List.mem_replicate.mp m).2];exact seal_empty _
  intro b _ step
  have e : nextMin A.length (bar x n) = none := by simp [nextMin,off]
  rw [e] at step;contradiction

theorem ticket (z x n : ℕ) : Ticket [] z (bar x n) := by
  refine ⟨by simp,?_⟩
  intro v m;rw [(List.mem_replicate.mp m).2];exact paid_empty _ _

theorem base : Start [] [] start := by
  have se : Sealed [[]] start := seal_bar _ _ _ _ mark3 (seal_bar _ _ _ _ mark4 (seal_empty _))
  have e : mark (priceRow 0 []) = none := rfl
  have se' : Sealed [] (forest ([]::start.cols)) := seal_cons.mpr ⟨by simp [Slots],by simp [Next,nextMin,e],se⟩
  have host : Host [] [] := by
    refine ⟨?_,List.Pairwise.nil,.stop,by simp [Slots]⟩
    intro p l
    obtain rfl : p=0 := by simp at l;exact l
    exact fun _ m => by contradiction
  refine ⟨host,⟨fit_cons.mpr ⟨line 0 2,fit_cons.mpr ⟨line 1 3,fit_empty _⟩⟩,se,?_⟩,?_,
    paid_cons.mpr ⟨ticket _ _ _,paid_cons.mpr ⟨ticket _ _ _,paid_empty _ _⟩⟩⟩
  · intro j b;change mark (priceRow 0 []) = _ at b;rw [e] at b;contradiction
  cases se' with | node h _ => exact h

theorem inside_bar (z x n : ℕ) : Inside z (bar x n) := by
  intro v m;rw [(List.mem_replicate.mp m).2];exact ⟨attach_empty _,nested_empty _⟩

theorem entrance : Entrance [] [] start := by
  refine ⟨ceilings_cons.mpr ⟨?_,ceilings_cons.mpr ⟨?_,by simp [Ceilings]⟩⟩,
    nested_cons.mpr ⟨inside_bar _ _ _,nested_cons.mpr ⟨inside_bar _ _ _,nested_empty _⟩⟩⟩
  · intro _ _ m;change mark (priceRow 1 (bar 0 3)) = _ at m;rw [mark3] at m;contradiction
  intro _ _ _ _ m;contradiction

theorem rank : Ranked 1 start.cols := by
  refine ranked_cons.mpr ⟨?_,ranked_cons.mpr ⟨by simp [Later],by simp [Ranked]⟩⟩
  intro x f P c R e y
  obtain rfl : x = 0 := (Option.some.inj f).symm
  cases P with
  | nil => obtain ⟨rfl,_⟩ := List.cons.inj e;contradiction
  | cons => simp at e

theorem position (v : Place z raw B c F) : B = [] ∧ c = bar 1 4 ∧ F = Tree.empty := by
  rcases v.cases' with ⟨T,e,rfl⟩|⟨P,a,T,q,H,U,e,m,u,rfl⟩
  · cases B with
    | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact ⟨rfl,rfl,rfl⟩
    | cons => simp at e
  have w : a = bar 1 4 := List.mem_singleton.mp (show a ∈ [bar 1 4] by rw [e];simp)
  subst a
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2
  exact (empty_no_place u).elim

end R5Z.HistStart.Bare
