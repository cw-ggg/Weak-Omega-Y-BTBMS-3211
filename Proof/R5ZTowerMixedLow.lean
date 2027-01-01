import R5ZTowerMixedGraph
import R5ZSiteRunPlus
/-! 原有低段中，任一首字母的升层只需要再查最小头一次。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000
namespace R5ZTowerMixed
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)
open LiftRun (yRun bRun)
open R5ZSiteRun (SYplus SBplus plusY plusB)
open R5ZTipDepth (run)
open R5ZTowerTerm (YMachine BMachine)
open R5ZRenameBT (least)

def LowY (x : Word) := ∀ d ∈ weak.blocks x, SYplus d
def LowB (y : Forest) := ∀ d ∈ ordinary.blocks y, SBplus d

open Site LiftRun in
theorem lowLetters (n : ℕ) : Pair weak Y SYplus Queries.ordinary B SBplus
    (Heads.letterY (run yRun bRun YMachine (n+2)))
    (Heads.letterB (run bRun yRun BMachine (n+2))) := by
  let u := run yRun bRun YMachine (n+1)
  let v := run bRun yRun BMachine (n+1)
  let r := R5ZTipDepth.resolve yRun bRun YMachine u
  let s := R5ZTipDepth.resolve bRun yRun BMachine v
  have i : u [4] = some least := LiftRun.firstY
    (R5ZTipDepth.resolve yRun bRun YMachine (run yRun bRun YMachine n)) (run yRun bRun YMachine n)
  have j : v least = some [4] := LiftRun.firstB
    (R5ZTipDepth.resolve bRun yRun BMachine (run bRun yRun BMachine n)) (run bRun yRun BMachine n)
  exact Site.pair (cap_source weak_source) (cap_source ordinary_source)
      (fun _ w => weak_support _ w.1) (fun _ w => ordinary_support _ w.1)
      (cap_graft ordinary_graft) weak_empty (cap_graft weak_graft) ordinary_empty
      (R5ZSiteRun.plusHeads (f:=run yRun bRun YMachine (n+2)) (k:=run bRun yRun BMachine (n+2))
        (fun k => R5ZSiteRun.stepY k r u i) (fun k => R5ZSiteRun.stepB k s v j)
        (R5ZSiteRun.next_stepY r u i) (R5ZSiteRun.next_stepB s v j))

theorem pair_of_calls {a : Forward} {b : Backward} {x : Word} {y : Forest}
    (p : Fixed Y x) (q : Fixed B y) (e : Y.score x = B.score y)
    (u : send a x = some y) (v : back b y = some x) : PairAt (Heads.fromBT a b) x y := by
  refine ⟨(callbacks p q).mpr ⟨u,v⟩,?_⟩
  obtain ⟨s,rfl,_⟩ := Y.fixed p
  obtain ⟨t,rfl,_⟩ := B.fixed q
  rw [Y.read,B.read] at e
  exact ⟨s,t,rfl,rfl,e⟩

theorem low (n : ℕ) : Leaves (LiftRun.Tower.toWeak (n+2)) LowY LowB where
  left x p h := by
    obtain ⟨y,u,q,k,e,v⟩ := (lowLetters n).cut_forward words forests plusY plusB p h
    exact ⟨y,pair_of_calls p q e u v,k⟩
  right y q h := by
    obtain ⟨x,v,p,k,e,u⟩ := (lowLetters n).cut_backward words forests plusY plusB q h
    exact ⟨x,pair_of_calls p q e u v,k⟩

end R5ZTowerMixed
