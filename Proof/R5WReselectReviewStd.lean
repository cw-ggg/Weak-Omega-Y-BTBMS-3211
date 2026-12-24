import R5Local

/-! 普通 BTBMS 的原版标准域。此处不假设整个普通域或截至 E 的良序。 -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace R5WReselectReview
open OmegaY.PTO WeakE R4Validity Ordinal TBMSY.BTBMS.NER
noncomputable section

abbrev point : BTBMS.Std := R4Validity.read stack
abbrev Cut := {x : BTBMS.Std // BTBMS.Std.lt x point}
abbrev below := Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x point)

theorem point_code : enc point.val = F := read_eq stack

/-- 直接按原版的零基父号及展开算子核对地址。 -/
theorem path3211 : ((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
    (fun x => BTBMS.expand x 1) = some point.val := by
  have raw : (Raw.fs (enc cap) 1).bind (fun y => Raw.fs y 1) = some F := by
    simp only [cap, enc_node, List.map_cons, List.map_nil, col, cell, enc_empty]
    decide +kernel
  rw [cap_step, Option.bind_some]
  rw [fs_eq (BTBMS.Closure.std_inL cap_std)] at raw
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp
    (show (BTBMS.expand cap 1).isSome from by
      cases e : BTBMS.expand cap 1 with
      | none => rw [e] at raw; contradiction
      | some => rfl)
  rw [hy, Option.map_some, Option.bind_some,
    fs_eq (BTBMS.Closure.std_inL (.expand 1 cap_std hy))] at raw
  obtain ⟨z,hz,he⟩ := Option.map_eq_some_iff.mp raw
  rw [hy, Option.bind_some, hz, enc_injective (he.trans point_code.symm)]

/-- `initial` 的向下封闭性保证满射，无须普通域的全局良序。 -/
def translate : R5Local.belowF ≃r below := by
  let f : R5Local.belowF ↪r below := {
    toFun := fun x => ⟨initial x.val, initial.map_rel_iff.mpr x.property⟩
    inj' := fun _ _ e => Subtype.ext (initial.injective (congrArg Subtype.val e))
    map_rel_iff' := initial.map_rel_iff }
  apply RelIso.ofSurjective f
  intro y
  obtain ⟨x,h⟩ := initial.mem_range_of_rel (a := stack) (b := y.val) y.property
  have t : prior x stack := initial.map_rel_iff.mp (h.symm ▸ y.property)
  exact ⟨⟨x,t⟩,Subtype.ext h⟩

/-- 以严格初段自身的良序定义秩。 -/
def rho3211 (w : IsWellOrder Cut below) : Ordinal.{0} := @Ordinal.type _ below w

theorem rank_std [IsWellOrder BTBMS.Std BTBMS.Std.lt] (w : IsWellOrder Cut below) :
    rho3211 w = Ordinal.typein BTBMS.Std.lt point := type_subrel _ _

theorem rank_stack [IsWellOrder Segment prior] (w : IsWellOrder Cut below) :
    rho3211 w = WeakE.rank stack := by
  letI := w
  exact (type_eq.mpr ⟨translate.symm⟩).trans (type_subrel prior stack)

theorem from_iso (h : Nonempty (R5Local.belowF ≃r Before)) :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) := by
  obtain ⟨e⟩ := h
  let j := e.symm.trans translate
  letI := j.symm.toRelEmbedding.isWellOrder
  exact ⟨inferInstance, type_eq.mpr ⟨j⟩, ⟨j⟩⟩

end
end R5WReselectReview
