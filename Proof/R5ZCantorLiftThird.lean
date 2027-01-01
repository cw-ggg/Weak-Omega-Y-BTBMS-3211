import R5ZCantorLiftInterval
/-! The next finite heads promote to two copies of the least letter. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZRenameBT (least)
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)
open R5ZRaisedY (promote prices lifted base raisedLetters topped lowerY cut7)

theorem single_seven : lowerY [7] = some [4] := by
  have h := raisedY
  change promote [4,7] = _ at h
  have p : prices [4,7] = some [] := by rfl
  have b : lifted [4,7] [] = base [7] := by rfl
  rw [promote,p,Option.bind_eq_bind,Option.bind_some,b] at h
  change ((([[7]].mapM lowerY).map (topped [])).bind fun l => some (R5ZRaisedY.book [4,7],l)) = _ at h
  cases e : lowerY [7] with
  | none => simp [List.mapM_cons,e] at h
  | some x =>
    simp [List.mapM_cons,e,topped] at h
    simp_all

theorem third_up : yRun.raise [4,7,7] = some (⟨[],[]⟩,[[4],[4]]) := by
  change promote [4,7,7] = _
  have p : prices [4,7,7] = some [] := by rfl
  have b : lifted [4,7,7] [] = base [7,7] := by rfl
  rw [promote,p,Option.bind_eq_bind,Option.bind_some,b]
  change ((([[7],[7]].mapM lowerY).map (topped [])).bind fun l => some (R5ZRaisedY.book [4,7,7],l)) = _
  rw [List.mapM_cons,single_seven,List.mapM_cons,single_seven];rfl

theorem third_upB : bRun.raise third = some (⟨[],[]⟩,[least,least]) := by rfl

theorem third_down : yRun.lower ⟨[],[]⟩ [[4],[4]] = some [4,7,7] := by
  obtain ⟨ds,p,_,k,_⟩ := R5ZRaiseGridY.plain R5ZSiteTwo.thirdY rfl
  obtain rfl : ds = [[4],[4]] := (Prod.mk.inj (Option.some.inj (p.symm.trans third_up))).2
  exact k

theorem third_stepY (r f : Forward) (v : f [4] = some least) :
    yRun.step bRun r f [4,7,7] = some third := by
  rw [step,if_neg (by decide +kernel),third_up,Option.bind_some,act,transfer]
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def,Option.bind_some,letterY v]
  rfl

theorem third_stepB (r f : Backward) (v : f least = some [4]) :
    bRun.step yRun r f third = some [4,7,7] := by
  rw [step,if_neg (by decide +kernel),third_upB,Option.bind_some,act,transfer]
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def,Option.bind_some,letterB v]
  exact third_down

theorem thirdY (r : Forward) : toB r [4,7,7] = some third := by
  change yRun.step bRun r (yRun.run bRun r (yRun.budget [4,7,7])) [4,7,7] = _
  rw [show yRun.budget [4,7,7] = 7 by decide +kernel]
  exact third_stepY r _ (firstY r (yRun.run bRun r 6))

theorem thirdB (r : Backward) : toY r third = some [4,7,7] := by
  change bRun.step yRun r (bRun.run yRun r (bRun.budget third)) third = _
  rw [show bRun.budget third = 9 by decide +kernel]
  exact third_stepB r _ (firstB r (bRun.run yRun r 8))
end R5Z.Cantor.Queries.LiftRun
