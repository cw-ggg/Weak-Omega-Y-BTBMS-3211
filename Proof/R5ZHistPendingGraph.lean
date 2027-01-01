import R5ZHistPendingPatch
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem richTrial : Introduce [] [] (fee 3) (forest [[(0,forest [bar 1 1])],bar 0 4]) (forest [[(1,forest [bar 2 1])],bar 1 4]) := by
  refine ⟨(forest [[(0,forest [bar 1 1])],bar 0 4]),(forest [[(1,forest [bar 2 1])],bar 1 4]),richPeels,richDrops,?_⟩
  have se := richDraw.closed (A := []) base.host.sound (early_fee 0 3) richStart.entry.closed
  exact sealed_close se (richDraw.formed richStart.entry.fit.1)

theorem richStep : ∃ t, attempt [] [] (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) (fee 3) = some (some t) ∧ Write [] [] t ∧
    t.kept = [[(0,forest [bar 1 1])]] ∧ t.read = (forest [[(1,forest [bar 2 1])],bar 1 4]) ∧ t.new = (forest [[(0,forest [bar 1 1])],bar 0 4]) ∧ t.result 0 = (forest [[(0,forest [bar 1 1])],bar 0 4]) := by
  let t : Patch := ⟨fee 3,(forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]),[[(0,forest [bar 1 1])]],[[(2,forest [bar 3 1])],bar 2 4],(forest [[(1,forest [bar 2 1])],bar 1 4]),(forest [[(0,forest [bar 1 1])],bar 0 4]),(forest [[(1,forest [bar 2 1])],bar 1 4]),Tree.empty⟩
  have cut : t.cut 0 [] = (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]).cols := by
    have hi : top 2 (fee 3) [[(2,forest [bar 3 1])],bar 2 4] = [[(2,forest [bar 3 1])],bar 2 4] := richDraw.high.symm
    have ch : t.child 0 = [[(2,forest [bar 3 1])],bar 2 4] := by
      change top 2 (fee 3) [[(2,forest [bar 3 1])],bar 2 4] ++ (PhysBT.body 2 (bottom 2 (fee 3) [[(2,forest [bar 3 1])],bar 2 4])).cols = _
      rw [bottom,hi];rfl
    rw [Patch.cut,if_pos (by rw [ch];rfl),ch]
    exact (congrArg (fun a => [(0,forest [bar 1 1])]::a::[[(2,forest [bar 3 1])],bar 2 4]) (show History.crown 0 [] (fee 3) [[(0,forest [bar 1 1])]] = bar 0 3 from
      (crown_shift (by simp [Earlier] : Earlier 0 []) (early_fee 0 3) [[(0,forest [bar 1 1])]]).symm.trans
        (congrArg (move 1 1) (bare_crown 3))))
  have write : Write [] [] t := by
    refine ⟨richDraw,richClose,richGT,?_,richTrial,?_⟩
    · obtain ⟨g,x,e⟩ := port_exists (key_fee 0 0)
      exact ⟨g,x,e,squeeze (richFixed g x e) (richBeta g x e).le richGT.le⟩
    rw [List.length_nil,cut];rfl
  exact ⟨t,from_tick (.grow rfl rfl write) (by rintro u e;obtain rfl := Option.some.inj e;exact richFit),
    write,rfl,rfl,rfl,rfl⟩

theorem richFlatFour : attempt [] [] (forest [[(0,forest [bar 1 1])],bar 0 4]) (fee 4) = some none := by
  apply from_tick _ (by simp)
  apply Tick.flat (P := [[(0,forest [bar 1 1])]]) (R := []) (V := Tree.empty) (G := Tree.empty) _ _ (empty_le_D3 _)
  · refine ⟨⟨(bare_gate 1 []).1,by intro _ e;contradiction⟩,by rfl,?_,by rfl⟩
    rw [List.length_nil,← crown_shift (by simp [Earlier]) (early_fee 0 4),
      show headColumn 0 (0+1) [] (fee 4) = bar 0 4 from bare_crown 4];rfl
  exact .empty
end R5Z.HistPending
