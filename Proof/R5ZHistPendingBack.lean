import R5ZHistPendingTable
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

theorem Pair.back (gap : Gap w d A B) (base : w ≤ x) (er : Early w s) (f : Formed (forest P))
    (old : Pair B (x+d) s (P.map (move w d)) T)
    (upper : ∀ g j : Port, g.x = x+1+P.length → g.s = s → j.x = g.x+d → j.s = g.s →
      beta j (forest T) ≤ shift w d (shift x (1+P.length) (forest P)) →
      beta g (forest R) ≤ shift x (1+P.length) (forest P)) : Pair A x s P R := by
  constructor
  · intro g pos same
    obtain ⟨j,h,u⟩ := raisePort g d
    obtain ⟨K,y,_⟩ := protect_unique g A f
    have z := old.1 j (by rw [h,pos]) (u.trans same)
    unfold Protected at z
    rw [← Phys.shift_cols,betaShift (base.trans_eq pos.symm) h u (same.symm ▸ er)] at z
    obtain rfl := shift_inj _ _ (close_same (gap_close gap y) z)
    exact y
  intro g pos same
  obtain ⟨j,h,u⟩ := raisePort g d
  have z := old.2 j (by rw [List.length_map];omega) (u.trans same)
  rw [List.length_map,← Phys.shift_cols,shift_square base] at z
  exact upper _ _ pos same h u z

/-- 增长见证中使用的闭合上界也可以抬到前一次投影的源端。 -/
theorem LocalTest.source (gap : Gap w d A B) (base : w ≤ x) (er : Early w s)
    (old : LocalTest B (x+d) s (P.map (move w d)) (move w d c) T)
    (sc : Scanned x s P) (bill : Bill x s P c) (f : Formed (forest P))
    (closed : Sealed (A ++ (P ++ [c])) (shift x (1+P.length) (forest P)))
    (cl : Sealed (A ++ (P ++ [c])) H) (m : forest (closeLevel (x+1+P.length) c) ≤ H)
    (hi : shift w d H < forest T) :
    Pair B (x+d) s (P.map (move w d)) T := by
  have v := gap.append (P ++ [c])
  rw [List.map_append,List.map_singleton] at v
  have t := v.seal.mpr closed
  rw [← shift_square base,Phys.shift_cols] at t
  have u := shift_le_shift_D3 w d m
  rw [Phys.shift_cols,← moved_close d (show w ≤ x+1+P.length by omega)] at u
  apply old (scanShift er base sc d) (bill.raised base er d) (by rw [← Phys.shift_cols];exact shifted_formed _ _ f)
    (by rw [List.length_map];exact t) _ (v.seal.mpr cl) _ hi
  rw [List.length_map,show x+d+1+P.length=x+1+P.length+d by omega];exact u

theorem LocalTest.back (gap : Gap w d A B) (base : w ≤ x) (er : Early w s)
    (old : LocalTest B (x+d) s (P.map (move w d)) (move w d c) T)
    (bound : ∀ Y, Sealed (A ++ (P ++ [c])) Y → Y < forest R → shift w d Y < forest T)
    (upper : Sealed (A ++ (P ++ [c])) (shift x (1+P.length) (forest P)) →
      ∀ g j : Port, g.x = x+1+P.length → g.s = s → j.x = g.x+d → j.s = g.s →
        beta j (forest T) ≤ shift w d (shift x (1+P.length) (forest P)) →
        beta g (forest R) ≤ shift x (1+P.length) (forest P)) : LocalTest A x s P c R := by
  intro sc bill f closed Y cl m hi
  exact Pair.back gap base er f (old.source gap base er sc bill f closed cl m (bound _ cl hi)) (upper closed)

theorem LocalTest.unshift (gap : Gap w d A B) (base : w ≤ x) (er : Early w s)
    (old : LocalTest B (x+d) s (P.map (move w d)) (move w d c) (R.map (move w d))) :
    LocalTest A x s P c R := by
  apply LocalTest.back gap base er old
  · intro Y _ hi;rw [← Phys.shift_cols];exact (shift_lt_shift _ _).mpr hi
  intro _ g j pos same h u z
  rw [← Phys.shift_cols,betaShift (by omega : w ≤ g.x) h u (by rw [same];exact er)] at z
  exact le_of_not_gt (fun b => z.not_gt ((shift_lt_shift _ _).mpr b))

theorem LocalTest.projected (gap : Gap w 1 A B) (base : w ≤ x) (er : Early w s)
    (old : LocalTest B (x+1) s (P.map (move w 1)) (move w 1 c) T)
    (form : Formed (forest T)) (se : Sealed (B ++ ((P ++ [c]).map (move w 1))) (forest T))
    (fin : Finish (A ++ (P ++ [c])) (project w (forest T)) (forest R)) : LocalTest A x s P c R := by
  apply LocalTest.back gap base er old
  · exact fun Y h hi => lt_of_not_ge fun l => hi.not_ge (fin.safe _ h l)
  intro closed g j pos same h u z
  exact projectBound (by omega) h u (by rw [same];exact er) (gap.append _) form se fin closed z
end R5Z.HistPending
