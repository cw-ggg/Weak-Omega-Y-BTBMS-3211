import R5ZSelfPassBTTop
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

abbrev keys3 := [short 0,due2,due3]

/-- 包括附件在内采集所有键，三处静态菜单分别从入场底体取得。 -/
theorem old_menu : menu 1 old = keys3 := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (by decide +kernel)
  intro u
  unfold menu candidates
  rw [if_pos (by rfl),List.mem_mergeSort,List.mem_dedup]
  change u ∈ [short 0,due2,due3] ↔ _
  rfl

theorem split_menu : menu 1 splitBody = keys3 := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (by decide +kernel)
  intro u
  unfold menu candidates
  rw [if_pos (by rfl),List.mem_mergeSort,List.mem_dedup]
  change u ∈ [short 0,due2,short 0,due2,due3] ↔ _
  simp only [keys3,List.mem_cons,List.not_mem_nil];tauto

theorem outer_menu : menu 0 middle = keys3 := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (by decide +kernel)
  intro u
  unfold menu candidates
  rw [if_pos (by rfl),List.mem_mergeSort,List.mem_dedup]
  change u ∈ [short 0,short 0,due2,short 0,due2,due3] ↔ _
  simp only [keys3,List.mem_cons,List.not_mem_nil];tauto

theorem outer : GuardSkip [] [] middle := by
  intro s m;rw [List.length_nil,outer_menu] at m
  rcases List.mem_cons.mp m with rfl|m
  · have off : ¬ Allowed 0 [] middle (short 0) := by
      intro a;exact a.2 (by simp [rest,priceRow]) (by decide +kernel)
    exact ⟨fun y => (off y).elim,.skip (fun y => off y.1)⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨fun _ => by decide +kernel,.skip (fun y => (by decide +kernel :
      (bottom 0 due2 middle.cols).head? ≠ some (History.crown 0 [] due2 (top 0 due2 middle.cols))) y.2)⟩
  rw [List.mem_singleton.mp m]
  exact ⟨fun _ => by decide +kernel,.skip (fun y => (by decide +kernel :
      (bottom 0 due3 middle.cols).head? ≠ some (History.crown 0 [] due3 (top 0 due3 middle.cols))) y.2)⟩

theorem idle_descend {A : Stack} {b : Column} {F : Forest} (skip : GuardSkip A b F) :
    Descend A b F (menu A.length F) F := by
  suffices ∀ L : Menu, L ⊆ menu A.length F → Descend A b F L F from this _ (List.Subset.refl _)
  intro L
  induction L with
  | nil => intro _;rfl
  | cons s L ih =>
    intro sub
    have m := sub List.mem_cons_self
    exact ⟨F,ih (fun _ n => sub (List.mem_cons_of_mem _ n)),.inl ⟨fixed_idle (menu_ok m)
      (fun h ne => (ne ((skip s m).1 h)).elim),rfl⟩⟩

theorem no_short (F : Forest) : ¬ Allowed 1 cap F (short 0) :=
  fun v => Bool.false_ne_true ((hit_short 0).symm.trans v.1)

theorem long_gate : Allowed 1 cap old due2 ∧ Allowed 1 cap splitBody due2 :=
  ⟨⟨by decide +kernel, fun _ => by decide +kernel⟩,open_long 0 true⟩

theorem last_flat : Tick [[]] cap old due3 none := by
  refine .flat (P:=[]) (R:=[]) (V:=Tree.empty) (G:=Tree.empty) ?_ ?_ le_rfl
  · exact ⟨⟨by decide +kernel,fun _ => by decide +kernel⟩,by decide +kernel,by decide +kernel,rfl⟩
  change Closes _ (project 1 (shift 1 1 Tree.empty)) Tree.empty
  rw [project_shift];exact .empty
end R5ZSelfPassBT
