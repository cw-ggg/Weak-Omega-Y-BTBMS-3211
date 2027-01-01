import R5ZHistPendingLegacy
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem richPass (g : Port) (gx : g.x = 0) (key : g.s = fee 3) (n : ℕ) :
    (Protect.line g g.start (protect g n g.start.inner)).cut (tokens ([(0,forest [bar 1 1])])) = none := by
  have upper : g.upper = Tree.empty := (List.append_singleton_inj.mp
    (show g.front ++ [g.upper] = fee 2 ++ [Tree.empty] from key)).2
  have quiet : Silent g.start.inner (gwordAt 0 (forest [bar 1 1])) := by
    intro a m p e
    change a ∈ [_] at m
    obtain rfl := List.mem_singleton.mp m
    have eq : 1 = p := WithBot.coe_injective e
    rw [← eq,Scope.inner,Port.start,gx];rfl
  have z := shield n (Scope.deeper g.first) quiet
  have y : (payment g g.start (protect g n g.start.inner) []).cut (toLex (0,forest [bar 1 1])) = none := by
    change ((Protect.inside g g.start _ [] 0).cut (forest [bar 1 1])).map _ = none
    rw [Protect.paid n g.first,if_neg _,z]
    · rfl
    intro yes
    have l := (Guard.Gate.at_slot.mp yes).2.2.2
    change relKey g.start.z (forest [bar 1 1]) ≤ g.upper at l
    rw [upper] at l
    exact l.not_gt ((relKey_lt_iff _ Tree.empty _).mpr (Forest.empty_lt (by simp [forest,Tree.empty])))
  change Guard.Pass.scan _ [] [toLex (0,forest [bar 1 1])] = none
  rw [Guard.Pass.no y];rfl
end R5Z.HistPending
