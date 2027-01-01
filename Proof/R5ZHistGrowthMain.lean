import R5ZHistGrowthRaw
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 字面 (6.1) 在本族的所有完整匹配处成立。 -/
theorem Ladder.raw (h : Ladder 0 n R) (k : KeyOK 0 s) : Raw [] [] (forest R) s := by
  intro P U V d
  obtain rfl := h.only k d.matched
  cases h with
  | nil => have y := d.layout;simp [Tree.cols] at y
  | @step _ n R u =>
    obtain ⟨rfl,rfl,rfl⟩ := d.same u.read
    obtain ⟨g,x,b⟩ := port_exists (key_fee 1 n)
    refine ⟨fun g _ _ => empty_fixed _ _,g,x,b,?_⟩
    rw [List.length_nil,Nat.add_zero,u.all_high,u.stops g x b];exact le_rfl

/-- 初始裸价链的充分且必要的单笔长度限制。 -/
theorem Ladder.tests (h : Ladder 0 n R) :
    Start [] [] (forest R) ∧ Entrance [] [] (forest R) ∧ Ranked 1 R ∧ Store [] [] (forest R) ∧
    Passing [] [] (forest R) ∧ Orderly 1 (forest R) ∧ (∀ s ∈ menu 0 (forest R), Raw [] [] (forest R) s) ∧
    (∀ s ∈ menu 0 (forest R), Shielded [] [] (forest R) s) ∧ (Ready [] [] (forest R) ↔ R.length ≤ 2) :=
  ⟨h.entry.1,h.entry.2,h.ranked,Ladder.store (A := []) h [],h.passing,h.orderly,
    fun _ m => h.raw (menu_ok m),h.shield,h.boundary.1⟩

theorem Ladder.image (h : Ladder 0 0 R) (l : R.length = k+1) :
    Descend (forest [bar 0 (k+3)]) (menu 0 (forest [bar 0 (k+3)])) (forest R) := by
  apply h.down (by intro y;rw [y] at l;contradiction) (by omega) (menu_order _ _)
  intro s;rw [source_keys];simp

/-- 真标准原件的根 0 保护档正移，及同一根用实际初菜单撤回。 -/
theorem many (k : ℕ) :
    let D := forest [bar 0 (k+3)]
    IsStd (forest ([]::D.cols)) ∧ ∃ R L, Ladder 0 0 R ∧ R.length = k+1 ∧
      Descend D (menu 0 D) (forest R) ∧ execute [] [] (forest R) = some L ∧
      Finished [] [] (forest R) L ∧ L.length = k ∧ Complete 0 (k+1) L ∧
      (∀ t ∈ L, Returns [] [] (forest R) (log 0 L) t.new) ∧ finalBody 0 (forest R) L = D ∧
      (Ready [] [] (forest R) ↔ k ≤ 1) ∧ (0 < k → ¬ IsStd (forest ([]::R))) := by
  obtain ⟨R,h,l⟩ := exists_ladder 0 0 (k+1)
  obtain ⟨L,e,f,u,t,y,_⟩ := h.native_result (by intro a;rw [a] at l;contradiction)
  rw [l,Nat.zero_add] at u y
  exact ⟨bare_std _,R,L,h,l,h.image l,e,f,by have := u.count;omega,u,t,y,
    by rw [h.boundary.1,l];omega,fun _ => h.not_native (by omega)⟩

end R5Z.HistGrowth
