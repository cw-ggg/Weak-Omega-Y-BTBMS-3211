import R5ZHistPendingPass
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem richBeta (g : Port) (gx : g.x = 0) (key : g.s = fee 3) : beta g (forest [[(0,forest [bar 1 1])],bar 0 4]) = forest [[(0,forest [bar 1 1])]] := by
  have yes : ahead g g.start (tokens ([(0,forest [bar 1 1])])) := by
    rw [ahead,receipt,gx,key]
    exact Protect.Later.left (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Forest.empty_lt (by simp [forest,Tree.empty])⟩) :
      toLex (0,(Tree.empty : Forest)) < toLex (0,forest [bar 1 1])) _ _
  have no : ¬ ahead g (advance g g.start (tokens ([(0,forest [bar 1 1])]))) (tokens (bar 0 4)) := by
    intro h
    apply h.2
    rw [receipt,gx,key]
    exact ⟨[toLex (0,Tree.empty)],rfl⟩
  rw [beta,clipped]
  change decodeRows (Guard.finish _ (trim g g.start (tokens ([(0,forest [bar 1 1])]) :: tokens (bar 0 4) :: []))) = _
  rw [trim_cons,if_pos yes,trim_cons,if_neg no]
  generalize sizeOf (forest [[(0,forest [bar 1 1])],bar 0 4]) = n
  change decodeRows (Guard.finish (Series.run (fun v => Protect.line g v (protect g n v.inner))
    (advance g) g.start) _) = _
  rw [Series.skip (fun v => Protect.line g v (protect g n v.inner)) (advance g) (z := g.start) (richPass g gx key n)]
  rfl

theorem richFixed (g : Port) (gx : g.x = 0) (key : g.s = fee 3) :
    Protected g [[]] (forest [[(0,forest [bar 1 1])]]) (forest [[(0,forest [bar 1 1])]]) := by
  have e := beta_fixed g (forest [[(0,forest [bar 1 1])],bar 0 4])
  rw [richBeta g gx key] at e
  unfold Protected
  rw [e]
  apply sealed_close
  · apply seal_cons.mpr
    refine ⟨?_,?_,seal_empty _⟩
    · intro v m;rw [List.mem_singleton.mp m];exact seal_bar _ _ _ _ (unmarked _ _ _) (seal_empty _)
    intro a _ step;contradiction
  exact formed_cons (by simp) (fun v m => by rw [List.mem_singleton.mp m];exact (fit_cons.mpr
    ⟨Bare.line 1 0,fit_empty _⟩).1) empty_formed
end R5Z.HistPending
