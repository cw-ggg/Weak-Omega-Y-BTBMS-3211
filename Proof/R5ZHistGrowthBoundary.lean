import R5ZHistGrowthShape
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem Ladder.guard (h : Ladder 0 n R) : ∀ q ∈ menu 0 (forest R), Guarded [] [] (forest R) q :=
  fun _ m => guarded h.entry.1.entry (h.direct (menu_ok m))

theorem Ladder.shield (h : Ladder 0 n R) : ∀ q ∈ menu 0 (forest R), Shielded [] [] (forest R) q :=
  fun _ m => (guard_iff h.entry.1.host h.entry.1.entry h.entry.2.shape (menu_ok m)).mp (h.guard _ m)

theorem Ladder.from_margins (h : Ladder 0 n R) (old : Margins [[]] R) : Ready [] [] (forest R) :=
  ready_of_static h.entry.1 h.entry.2 h.ranked (Ladder.store (A := []) h []) old h.passing h.orderly h.shield

theorem Ladder.opening_le (h : Ladder 0 n R) (o : Opening [] [] (forest R)) : R.length ≤ 2 := by
  by_contra! big
  obtain ⟨L,e,_,c,_⟩ := h.restore (by intro y;rw [y] at big;contradiction)
  have u : Ready [] [] (forest R) := ⟨o,h.orderly,h.guard⟩
  obtain ⟨L',y,_,_,l⟩ := HistStart.restore u
  obtain rfl := Option.some.inj (e.symm.trans y)
  have a := c.count;omega

private theorem short_margin (h : Ladder x n R) (l : R.length ≤ 1) (A : Stack) (a : Column) :
    Margin A a (forest R) := by
  intro B c H i v _
  obtain ⟨T,y,rfl⟩ := h.location v
  rw [y,List.length_append,List.length_cons] at l
  rw [List.eq_nil_of_length_eq_zero (show T.length = 0 by omega)]
  exact empty_le_D3 _

theorem Ladder.short (h : Ladder x n R) (l : R.length ≤ 2) (A : Stack) : Margins A R := by
  induction h generalizing A with
  | nil => simp [Margins]
  | step u ih =>
    rw [List.length_cons] at l
    exact margins_cons.mpr ⟨fun _ => short_margin u (by omega) _ _,ih (by omega) _⟩

/-- 保护与穿越都成立，真正阻止多笔的是要求冠内更高且未办的门预先服从整棵界。 -/
theorem Ladder.boundary (h : Ladder 0 n R) :
    (Ready [] [] (forest R) ↔ R.length ≤ 2) ∧ (Opening [] [] (forest R) ↔ R.length ≤ 2) ∧
    (Margins [[]] R ↔ R.length ≤ 2) := by
  have ready := fun l => h.from_margins (h.short l _)
  exact ⟨⟨fun a => h.opening_le a.toOpening,ready⟩,⟨h.opening_le,fun l => (ready l).toOpening⟩,
    ⟨fun m => h.opening_le (h.from_margins m).toOpening,fun l => h.short l _⟩⟩

theorem Ladder.not_native (h : Ladder 0 n R) (l : 1 < R.length) : ¬ IsStd (forest ([]::R)) := by
  intro std
  have st : StackAt (forest ([]::R)) ⟨[],0⟩ [] := ⟨rfl,by simp⟩
  have eq : Phys.body (forest ([]::R)) ⟨[],0⟩ = forest R := by
    have b : stays 0 = PhysBT.below 0 := by funext a;cases a with
      | nil => rfl
      | cons p a => cases p;rfl
    rw [Phys.body,show follow (forest ([]::R)) ⟨[],0⟩ = R by rfl,segment,
      show ColAddr.num 0 ⟨[],0⟩ = 0 by rfl,b]
    exact h.body
  have z := execute_native (b := []) std st rfl (eq.symm ▸ h.entry.1.entry.closed)
  rw [eq] at z
  obtain ⟨L,e,_,c,_⟩ := h.restore (by intro y;rw [y] at l;contradiction)
  obtain rfl := Option.some.inj (e.symm.trans z)
  have a := c.count;rw [List.length_nil] at a;omega

end R5Z.HistGrowth
