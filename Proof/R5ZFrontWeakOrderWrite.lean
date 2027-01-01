import R5ZFrontWeakOrderLayout

/-! 在写侧只查单树形状与紧邻两根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZFrontWeakOrder
open R5ZStableScanY R5ZStableLineY
open R5ZZoneYRun (Stop)
open R5ZStableEntryY (level copyRow)
open R5Z R5Z.OY R5Z.Fee OmegaY.Normalization Scale Table
open R5Z.Outer (entry)
variable {w : List ℕ} {l : List YTree}

theorem evens (z n : ℕ) : writeBlock z (node 0 n) = some (digits 0 n) := by
  have h : (List.replicate n evenTree).all evenChild := by
    apply List.all_eq_true.mpr
    intro t i
    obtain rfl := (List.mem_replicate.mp i).2
    rfl
  rw [writeBlock,node,basal _ h,Option.bind_eq_bind,Option.bind_some,render_eq]
  simp only [List.length_replicate,List.replicate_zero,List.nil_append]
  have a : fillRoot [entry 2 (level 0)] = some ⟨ground,secondRow,level 0,none⟩ := rfl
  rw [decode,a,Option.bind_eq_bind,Option.bind_some,root_value,Option.bind_eq_bind,Option.bind_some]
  have e : [entry z secondRow] ≠ copyRow z := by simp [copyRow]
  have c : (fillChild z ⟨ground,secondRow,level 0,none⟩ [entry z secondRow]).bind
      (save (profile (0+8))) = some 13 := by rw [fillChild,if_neg e,if_pos rfl];rfl
  have m : (List.replicate n [entry z secondRow]).mapM (fun b =>
      (fillChild z ⟨ground,secondRow,level 0,none⟩ b).bind (save (profile (0+8)))) =
      some (List.replicate n 13) := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.mapM_cons,c,Option.bind_eq_bind,Option.bind_some,ih];rfl
  rw [m];rfl

theorem write_node (z d n : ℕ) : writeBlock z (node d n) = some (digits d n) := by
  cases d with
  | zero => exact evens z n
  | succ d => exact write_private z d n

/-- 后根至多增四。此单侧检验允许并未通过返回检验的候选。 -/
inductive Fits : List YTree → Prop where
  | nil : Fits []
  | cons {ts : List YTree} (d n : ℕ) :
      (∀ e m, ts.head? = some (node e m) → e ≤ d+4) → Fits ts → Fits (node d n :: ts)

theorem Layout.emit (a : Layout w l) (z : ℕ) : R5ZStableLineY.emit l z = some w := by
  induction a generalizing z with
  | nil => rfl
  | cons d n _ _ ih => rw [emit_cons,write_node,Option.bind_some,ih];rfl

theorem Layout.fits (a : Layout w l) : Fits l := by
  induction a with
  | nil => exact .nil
  | cons d n p q ih =>
    refine .cons d n ?_ ih
    intro e m h
    cases q with
    | nil => contradiction
    | cons j k _ _ =>
      have b := ((node_order j k e m).2.mp (Option.some.inj h)).1
      have u := p (j+8) rfl
      omega

theorem Fits.layout (a : Fits l) : ∃ w, Layout w l := by
  induction a with
  | nil => exact ⟨_,.nil⟩
  | cons d n p _ ih =>
    obtain ⟨w,b⟩ := ih
    refine ⟨_,.cons d n ?_ b⟩
    cases b with
    | nil => simp [Stop]
    | cons j k _ _ =>
      intro x i
      have e : j+8 = x := Option.some.inj i
      have u := p j k rfl
      omega

theorem printed_iff : Printed w l ↔ Fits l ∧ writeY l = some w := by
  constructor
  · rintro ⟨v,rfl,a⟩
    exact ⟨a.fits,by rw [writeY,a.emit];rfl⟩
  rintro ⟨a,b⟩
  obtain ⟨v,h⟩ := a.layout
  rw [writeY,h.emit] at b
  exact ⟨v,(Option.some.inj b).symm,h⟩
end R5ZFrontWeakOrder
