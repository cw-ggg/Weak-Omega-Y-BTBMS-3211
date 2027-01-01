import R5ZHistEntryDown
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem Blocks.roundTrip (h : Blocks 0 0 (k+1) R) :
    let D := forest [[(0,forest [bar 1 1])],bar 0 (k+3)]
    Phys.body (forest ([]::R)) ⟨[],0⟩ = forest R ∧
    Down [] [] D (menu 0 D) (forest R) ∧
    (∀ s ∈ menu 0 (forest R), Table [[]] (forest R) s) ∧
    Domain [] [] (Reach [] [] (forest R)) ∧
    ∃ L, execute [] [] (forest R) = some L ∧ Finished [] [] (forest R) L ∧
      Full 0 k L ∧ (∀ t ∈ L, Returns [] [] (forest R) (log 0 L) t.new) ∧
      Returns [] [] (forest R) (log 0 L) (forest R) ∧ finalBody 0 (forest R) L = D ∧
      (1 < k → ¬ Ready [] [] (forest R)) ∧ (0 < k → ¬ IsStd (forest ([]::R))) := by
  intro D
  obtain ⟨L,e,f⟩ := h.run (menu_order 0 (forest R)) (fun _ m => menu_ok m) (fun _ a b => h.key a b.le)
  change execute [] [] (forest R) = some L at e
  obtain ⟨L',a,u⟩ := total h.entry.1 h.domain .start
  obtain rfl := Option.some.inj (e.symm.trans a)
  have y := lastBody h f u.trace
  rw [Nat.zero_add] at y
  refine ⟨h.actual,h.forward,fun _ m => h.table rfl (menu_ok m).2.1,h.domain,L,e,u,f,eachReturn f u.trace,
    returns f u.trace h le_rfl rfl,y,?_,?_⟩
  · intro big ready
    obtain ⟨_,a,_,_,l⟩ := HistStart.restore ready
    obtain rfl := Option.some.inj (e.symm.trans a)
    exact big.not_ge (f.1 ▸ l)
  intro pos std
  have st : StackAt (forest ([]::R)) ⟨[],0⟩ [] := ⟨rfl,by simp⟩
  have z := execute_native (b := []) std st rfl (h.actual.symm ▸ h.entry.1.entry.closed)
  rw [h.actual,e] at z
  obtain rfl := Option.some.inj z
  exact pos.ne f.1

/-- 每一长度都可由同一类两列底体正移得到，每次撤回都保留非裸首列。 -/
theorem nonbare (k : ℕ) :
    let D := forest [[(0,forest [bar 1 1])],bar 0 (k+3)]
    ∃ R L, Blocks 0 0 (k+1) R ∧ Down [] [] D (menu 0 D) (forest R) ∧
      execute [] [] (forest R) = some L ∧ Finished [] [] (forest R) L ∧ L.length = k ∧
      (∀ t ∈ L, t.kept = [[(0,forest [bar 1 1])]] ∧ Returns [] [] (forest R) (log 0 L) t.new) ∧
      finalBody 0 (forest R) L = D := by
  obtain ⟨R,h⟩ := existsBlocks 0 0 (k+1)
  obtain ⟨_,p,_,_,L,e,u,f,y,_,g,_⟩ := h.roundTrip
  refine ⟨_,_,h,p,e,u,f.1,?_,g⟩
  intro t m
  obtain ⟨_,_,_,w⟩ := f.2.1 t m
  exact ⟨w.2.1,y t m⟩
end R5Z.HistEntry
