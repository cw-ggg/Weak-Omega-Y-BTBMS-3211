import R5ZSelfPassBTChecks
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

theorem physical : R5ZStableProtectBT.Result H T := by
  rw [R5ZStableProtectBT.Result,decoded]
  refine ⟨up_iff,down_iff,?_⟩
  intro d
  simp only [down_iff,exists_eq_left,H,eq_comm]

theorem inflate_iff (J : Forest) : inflate B₀ = some J ↔ Up B₀ J := by
  rw [up_iff,inflate_original,Option.some.injEq,eq_comm]

theorem deflate_iff (E : Forest) : deflate T = some E ↔ Down T E := by
  rw [down_iff,deflate_table,Option.some.injEq,eq_comm]

theorem inflate_head_iff (J : Forest) : inflateHead H = some J ↔ Up (decodeHead H) J := by
  rw [decoded,up_iff,inflate_head,Option.some.injEq,eq_comm]

theorem deflate_head_iff (d : Forest) : deflateHead T = some d ↔ ∃ E, Down T E ∧ encodeHead E = d := by
  rw [physical.2.2,deflate_head,Option.some.injEq,eq_comm]

theorem roundtrip :
    (inflate B₀).bind deflate = some B₀ ∧ (deflate T).bind inflate = some T ∧
    (inflateHead H).bind deflateHead = some H ∧ (deflateHead T).bind inflateHead = some T := by
  simp only [inflate_original,deflate_table,inflate_head,deflate_head,Option.bind_some,and_self]

/-- §6.1 (6.1) 在本例唯一改写的保护键。先取实际的空高段，再在匹配根按同一键首截。 -/
theorem active_image : top 1 due2 splitBody.cols = [] ∧
    bottom 1 due2 splitBody.cols = History.crown 1 cap due2 [] :: [pay 2] ∧
    top 2 due2 [pay 2] = [pay 2] ∧
    (∀ g : Protect.Port, g.x = 1 → g.s = due2 → Protect.Protected g [[],cap] Tree.empty Tree.empty) ∧
    (∀ j : Protect.Port, j.x = 2 → j.s = due2 → Protect.beta j movedBody = Tree.empty) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro g _ _
    have h : Protect.beta g Tree.empty = Tree.empty := le_antisymm (Protect.beta_le _ _) (empty_le_D3 _)
    rw [Protect.Protected,h];exact .empty
  intro j x y
  have u : Above j.x j.s j.start.z (pay 2) := by
    rw [Protect.Port.start];dsimp only;rw [x,y]
    refine ⟨by decide +kernel,2,rfl,le_rfl,fun _ => ⟨2,?_,by decide +kernel⟩⟩
    rintro (_|_|_|k) h <;> first | rfl | omega
  apply (HistGrowth.zero_cut j u []).mpr
  rw [Protect.Port.start];dsimp only;rw [x,y];exact List.prefix_iff_eq_take.mpr (by decide +kernel)

theorem amounts : pureTop 0 [] (forest [pay 0]) = some (short 0) ∧
    priceRow 2 (pay 1) = [(1,D 0),(1,I true),(1,Tree.empty)] ∧
    charge 1 (priceRow 2 (pay 1)) = due3 ∧ short 0 < due2 ∧ due2 < due3 ∧
    lowColumn 2 pairRow = transfer := by decide +kernel
end R5ZSelfPassBT
