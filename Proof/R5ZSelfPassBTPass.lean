import R5ZSelfPassBTLow
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

abbrev Up := R5ZStableProtectBT.Inflate
abbrev Down := R5ZStableProtectBT.Deflate

theorem passes : Up B₀ T ∧ Down T B₀ := by
  exact ⟨⟨upper,middle,middle,highest,top_rest,guard_both.1,idle_descend outer,low_both.1⟩,
    ⟨middle,upper,[],low_both.2,outer.run,guard_both.2,top_rest,highest_back.1⟩⟩

theorem up_iff (J : Forest) : Up B₀ J ↔ J = T := by
  have u := passes.1
  rw [← decoded] at u ⊢
  exact ⟨fun v => R5ZStableProtectBT.inflate_unique real stable_head finite v u,by rintro rfl;exact u⟩

theorem down_iff (E : Forest) : Down T E ↔ E = B₀ :=
  ⟨fun v => R5ZStableProtectBT.deflate_unique v passes.2,by rintro rfl;exact passes.2⟩
