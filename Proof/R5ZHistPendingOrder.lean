import R5ZHistPendingShape
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem richEntrance : Entrance [] [] (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) := by
  refine ⟨ceilings_cons.mpr ⟨?_,ceilings_cons.mpr ⟨?_,ceilings_cons.mpr ⟨?_,ceilings_cons.mpr
    ⟨?_,by simp [Ceilings]⟩⟩⟩⟩,nested_cons.mpr ⟨richInside 0,nested_cons.mpr ⟨inside_bar _ _ _,
    nested_cons.mpr ⟨richInside 2,nested_cons.mpr ⟨inside_bar _ _ _,nested_empty _⟩⟩⟩⟩⟩
  all_goals intro _ _ y;contradiction

theorem rankedRich : Ranked 1 (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]).cols := by
  refine ranked_cons.mpr ⟨?_,ranked_cons.mpr ⟨?_,ranked_cons.mpr ⟨?_,ranked_cons.mpr
    ⟨by simp [HistLocal.Later],by simp [Ranked]⟩⟩⟩⟩
  all_goals
    intro x f P c R e y
    obtain rfl := (Option.some.inj f).symm
  · have m : c ∈ [bar 0 3,[(2,forest [bar 3 1])],bar 2 4] := by rw [e];simp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · rw [row_eq];decide
    all_goals contradiction
  · have m : c ∈ [[(2,forest [bar 3 1])],bar 2 4] := by rw [e];simp
    rcases List.mem_cons.mp m with rfl|m
    · contradiction
    obtain rfl := List.mem_singleton.mp m;contradiction
  obtain rfl := List.mem_singleton.mp (show c ∈ [bar 2 4] from by rw [e];simp)
  rw [row_eq];decide

theorem orderlyRich : Orderly 1 (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) := by
  intro P c T eq p pay
  change [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4] = _ at eq
  cases P with
  | nil => intro B c F v q H m;simp;omega
  | cons a P =>
    replace eq := (List.cons.inj eq).2
    cases P with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain rfl : 0=p := Option.some.inj pay
      exact clearOfImage (D := forest [bar 0 3,[(1,forest [bar 2 1])],bar 1 4]) rfl
    | cons a P =>
      replace eq := (List.cons.inj eq).2
      cases P with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj eq
        obtain rfl : 2=p := Option.some.inj pay
        intro B c F v q H m;simp;omega
      | cons a P =>
        replace eq := (List.cons.inj eq).2
        cases P with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          obtain rfl : 2=p := Option.some.inj pay
          exact clearOfImage (x := 2) (d := 1) (D := forest [bar 2 4]) rfl
        | cons => simp at eq
end R5Z.HistPending
