import R5ZHistEntryFamily
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

/-- 只取实写菜单倒走。每次写回删尽，且正向未误取纯口时，逐笔复原，无需给出中间态。 -/
theorem rewind (e : exec A b M D = some L) (tr : Trace A b D L)
    (ends : ∀ t ∈ L, t.result A.length = t.new)
    (pure : ∀ t ∈ L, rest (priceRow A.length b) t.fee = [] → pureTop A.length b t.new ≠ some t.fee) :
    (∀ t ∈ L, Put A b t.fee (t.result A.length) t.before) ∧
    Down A b (finalBody A.length D L) (L.map Patch.fee) D := by
  have each : ∀ t ∈ L, Put A b t.fee (t.result A.length) t.before := by
    intro t m0
    obtain ⟨w,o,f,_⟩ := tr.each t m0
    apply reverseWrite w o f _ (pure _ m0)
    have y := congrArg Tree.cols (ends _ m0)
    rw [Patch.result,Tree.cols,PhysBT.shift_cols] at y
    have l := congrArg List.length y
    simp at l
    exact cols_inj l
  refine ⟨each,?_⟩
  clear ends pure tr
  induction M generalizing D L with
  | nil => simp only [exec_nil,Option.some.injEq] at e;subst L;rfl
  | cons s M ih =>
    rcases exec_cons e with ⟨_,y⟩|⟨t,V,rfl,k,y⟩
    · exact ih y each
    obtain ⟨rfl,_,_⟩ := tick_write k
    exact downCons (ih y (fun _ m => each _ (List.mem_cons_of_mem _ m))) (each _ List.mem_cons_self)

/-- 初表只用真实正向输出给定。读入和倒序重放均由此输出推出。 -/
theorem image (k : ℕ) :
    let D := forest [[(0,forest [bar 1 1])],bar 0 (k+3)]
    (∃! F, Down [] [] D (menu 0 D) F) ∧
    ∀ F, Down [] [] D (menu 0 D) F →
      Phys.body (forest ([]::F.cols)) ⟨[],0⟩ = F ∧
      (∀ s ∈ menu 0 F, Table [[]] F s) ∧ Domain [] [] (Reach [] [] F) ∧
      ∃ L, execute [] [] F = some L ∧ Finished [] [] F L ∧ L.length=k ∧
        (∀ t ∈ L, t.kept = [[(0,forest [bar 1 1])]] ∧ Returns [] [] F (log 0 L) t.new ∧
          Put [] [] t.fee (t.result 0) t.before) ∧
        finalBody 0 F L = D ∧ Down [] [] D (L.map Patch.fee) F := by
  obtain ⟨R,h⟩ := existsBlocks 0 0 (k+1)
  intro D
  refine ⟨⟨_,h.forward,fun _ v => (h.canonical _).mp v⟩,?_⟩
  intro F v
  rw [(h.canonical _).mp v]
  obtain ⟨y,_,tab,dom,L,e,u,f,rt,_,g,_⟩ := h.roundTrip
  have last : ∀ t ∈ L, t.result 0 = t.new := by
    intro t m0
    obtain ⟨_,_,_,w⟩ := f.2.1 _ m0;exact w.2.2.1
  obtain ⟨each,r⟩ := rewind (M := menu 0 (forest R)) e u.trace last (by
    intro t m0 _ p
    obtain ⟨i,_,hi,_,_,_,q⟩ := f.2.1 _ m0
    rw [show 0+k-i=0+k-i-1+1 by omega] at q
    obtain ⟨_,a,_⟩ := blocks_step.mp q
    rw [← HistRun.unpack t.new,a] at p;contradiction)
  refine ⟨y,tab,dom,L,e,u,f.1,?_,g,?_⟩
  · intro t m0
    obtain ⟨_,_,_,w⟩ := f.2.1 _ m0
    exact ⟨w.2.1,rt _ m0,each _ m0⟩
  rw [List.length_nil,g] at r;exact r
end R5Z.HistEntry
