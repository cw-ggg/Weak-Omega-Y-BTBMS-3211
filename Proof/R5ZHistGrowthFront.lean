import R5ZHistStartEntry
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

/-- 未补首截为空恰当且仅当第一棵直接高根先付满整笔。 -/
theorem zero_cut (g : Protect.Port) (r : Above g.x g.s g.start.z a) (R : Stack) :
    Protect.beta g (forest (a::R)) = Tree.empty ↔ bill g.x g.s <+: priceRow g.start.z a := by
  rw [Protect.beta,Protect.clipped]
  change Protect.decodeRows (Guard.finish _ (Protect.trim g g.start (tokens a :: _))) = _ ↔ _
  rw [Protect.trim_cons,Protect.root_test g.first r]
  by_cases h : bill g.x g.s <+: priceRow g.start.z a
  · rw [if_neg (not_not.mpr h)];exact iff_of_true rfl h
  rw [if_pos h,iff_false_intro h,iff_false]
  generalize sizeOf (forest (a :: R)) = n
  let f := fun m : Protect.Scope => Protect.line g m (Protect.protect g n m.inner)
  change Protect.decodeRows (Guard.finish (Series.run f (Protect.advance g) g.start) _) ≠ _
  cases e : (f g.start).cut (tokens a) with
  | none => rw [Series.skip _ _ e];simp [Protect.decodeRows,Tree.empty]
  | some Y => rw [Series.take _ _ e];simp [Protect.decodeRows,Tree.empty]

theorem disjoint (h : Hit w (shift w 1 H) J) : False := by
  obtain ⟨_,a,_,f,_,u⟩ := h.layout 0
  change gword _ = _ at u
  rw [gword_shift] at u
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (show a ∈ (gword H).map (GAtom.map (shiftVal w 1)) by rw [u];simp)
  obtain ⟨i,j,b⟩ := v
  change b.map (shiftVal w 1) = ↑w at f
  cases b with
  | bot => contradiction
  | coe p =>
    have y : shiftVal w 1 p = w := WithBot.coe_injective f
    unfold shiftVal at y;split at y <;> omega

private theorem reverse_prefix (h : moved w 1 (bill w s) <+: moved w 1 (priceRow (w+1) l)) :
    bill w s <+: priceRow (w+1) l := by
  apply List.prefix_iff_eq_take.mpr
  apply moved_inj w 1
  simpa only [moved,List.length_map,List.map_take] using List.prefix_iff_eq_take.mp h

theorem lower_bill (h : Early w s) (r : bill (w+1) s <+: priceRow (w+1+1) (move w 1 l)) :
    bill w s <+: priceRow (w+1) l := by
  apply reverse_prefix
  have e := moved_inner 1 (Nat.le_succ w) l
  unfold PhysBT.row at e
  rw [← moved_bill,shiftVal,if_pos le_rfl,show fees w 1 s = s from early_fixed _ le_rfl h,← e]
  exact r

end R5Z.HistGrowth
