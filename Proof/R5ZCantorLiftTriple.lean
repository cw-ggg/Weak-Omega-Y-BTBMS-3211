import R5ZCantorLiftCap
/-! The actual two promotion procedures agree for all terminal resolvers
    on trees whose heads are bounded by the third head. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open Heads (Forward Backward)
open Weak (Word)
open BTBMS (Forest)
open Site

section
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : Face α} {D : Face β}
  {N : Names α} {M : Names β} {x : α} {y : β} {g : α → Option β}

theorem empty_head (a : A.Model N) (b : D.Model M) (u : A.real x) (v : D.real y)
    (p : A.q.support x = []) (q : D.q.support y = []) (e : g x = some y) (f : α → Option β) :
    A.q.applyBlock (A.alphabet D g) f x = some y := by
  have k : A.dense x = some x := a.law.identity _ u _ (by rw [p];simp)
  rw [applyBlock,p,List.mapM_nil,Option.pure_def,Option.bind_some,Face.alphabet,k,Option.bind_some,e,Option.bind_some]
  exact b.law.identity _ v _ (by rw [q];simp)
end

theorem blankY : weak.support [4,7,7] = [] := by decide +kernel
theorem blankB : Queries.ordinary.support third = [] := by decide +kernel

theorem three (r : Forward) (s : Backward) :
    Pair weak Y (ClosedHead R5ZZoneYRun.RealHead [4,7,7])
      Queries.ordinary B (ClosedHead R5ZZoneBTRun.RealHead third)
      (yFace.alphabet bFace (toB r)) (bFace.alphabet yFace (toY s)) := by
  have h := R5ZSiteTwo.on_first (leastY r) (secondY r) (leastB s) (secondB s)
  apply cap_pair h _ _ R5ZSiteTwo.thirdY R5ZSiteTwo.thirdB blankY blankB
  · exact empty_head Heads.weak_model Heads.ordinary_model R5ZSiteTwo.thirdY R5ZSiteTwo.thirdB
      blankY blankB (thirdY r)
  · exact empty_head Heads.ordinary_model Heads.weak_model R5ZSiteTwo.thirdB R5ZSiteTwo.thirdY
      blankB blankY (thirdB s)
  · exact fun _ => and_congr_right R5ZSiteTwo.headsY
  · exact fun _ => and_congr_right R5ZSiteTwo.headsB

def threeY := Capped ySite R5ZYFirst.Native [4,7,7]
def threeB := Capped bSite R5ZSupportBT.Supplied third

theorem ycut : SupplyCut R5ZYFirst.Native threeY := cap_cut weak_source _
theorem bcut : SupplyCut R5ZSupportBT.Supplied threeB := cap_cut ordinary_source _

theorem letters (r : Forward) (s : Backward) : Pair weak Y threeY Queries.ordinary B threeB
    (Heads.letterY (toB r)) (Heads.letterB (toY s)) :=
  Site.pair (cap_source weak_source) (cap_source ordinary_source)
    (fun _ v => weak_support _ v.1) (fun _ v => ordinary_support _ v.1)
    (cap_graft ordinary_graft) weak_empty (cap_graft weak_graft) ordinary_empty (three r s)

theorem edgeY : ∀ d ∈ weak.blocks R5ZSiteTwo.endY, threeY d := by
  rw [R5ZSiteTwo.edge_blocks,List.forall_mem_singleton]
  exact ⟨R5ZYFirst.native_iff.mpr R5ZSiteTwo.thirdY.1,
    show ∀ h ∈ [[4,7,7]], h ≤ [4,7,7] from List.forall_mem_singleton.mpr le_rfl⟩

theorem edgeB : ∀ d ∈ Queries.ordinary.blocks R5ZSiteTwo.endB, threeB d := by
  rw [R5ZSiteTwo.edge_blocksB,List.forall_mem_singleton]
  exact ⟨R5ZSiteTwo.thirdB.1,show ∀ h ∈ [third], h ≤ third from List.forall_mem_singleton.mpr le_rfl⟩
end R5Z.Cantor.Queries.LiftRun
