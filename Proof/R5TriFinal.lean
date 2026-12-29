import R5TriTarget
import R5TriPush
import R5TriPaste

/-! 无提取弱岩浆 ω-Y 全序、原版 iBLP 的 030111 严格初段与普通 BTBMS 的 3211 严格初段。 -/
set_option autoImplicit false
namespace R5TriFinal
open IBLP IBLP.WF030 IBLP.Shift OmegaY.PTO R5WReselectReview

theorem cuts (K : ℕ) : R5TriTarget.Cuts K :=
  ⟨R5TriPush.push, R5TriPaste.paste⟩

theorem actions (K : ℕ) : R5TriTarget.Actions K :=
  ⟨R5TriPush.localPush, R5TriPaste.splice⟩

/-- 原版 iBLP 地址处的秩恰为弱岩浆全序的序型。 -/
theorem equality : OmegaY.PTO.omegaType = IBLP.Shift.R (IBLP.WF030.fromLimit 0 [3,0,1,1,1]) :=
  R5TriTarget.physical fun K _ => cuts K

theorem equality3211 : IBLP.Shift.R (IBLP.WF030.fromLimit 0 [3,0,1,1,1]) =
    rho3211 R5WEquality.wellOrder :=
  equality.symm.trans R5WEquality.equality

theorem native : R5TriTarget.Native :=
  R5TriTarget.physical_native fun K _ => cuts K

/-- 直接检查两端地址。普通侧从 `seed 3`依次展开 2、1、1。 -/
theorem address_path : IBLP.Path IBLP.D (IBLP.WF030.fromLimit 0 [3,0,1,1,1]) :=
  R5TriTarget.address_path

theorem expand3211 : ((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
    (fun x => BTBMS.expand x 1) = some (R4Validity.read WeakE.stack).val :=
  R5WEquality.expand3211

/-- 良序证书仅覆盖普通标准域中严格小于 3211 的部分。 -/
theorem wellOrder3211 : IsWellOrder {x : BTBMS.Std // BTBMS.Std.lt x (R4Validity.read WeakE.stack)}
    (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack))) :=
  R5WEquality.wellOrder

theorem omega3211 : OmegaY.PTO.omegaType =
    @Ordinal.type _ (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack)))
      wellOrder3211 :=
  equality.trans equality3211

/-- 两个严格初段均按原生关系计序型。 -/
theorem endpoint :
    @Ordinal.type _ (IBLP.Shift.priorTo (IBLP.WF030.fromLimit 0 [3,0,1,1,1]))
        (order_below address_path) = OmegaY.PTO.omegaType ∧
    OmegaY.PTO.omegaType = IBLP.Shift.R (IBLP.WF030.fromLimit 0 [3,0,1,1,1]) ∧
    IBLP.Shift.R (IBLP.WF030.fromLimit 0 [3,0,1,1,1]) =
      @Ordinal.type _ (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack)))
        wellOrder3211 :=
  ⟨(strict_rank address_path).trans equality.symm, equality, equality3211⟩

noncomputable def iblpOmega : priorTo (fromLimit 0 [3,0,1,1,1]) ≃r OmegaY.PTO.Before := by
  letI := order_below address_path
  exact Classical.choice (Ordinal.type_eq.mp endpoint.1)

noncomputable def omegaBTBMS : OmegaY.PTO.Before ≃r
    Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack)) :=
  R5WEquality.iso

noncomputable def iblpBTBMS : priorTo (fromLimit 0 [3,0,1,1,1]) ≃r
    Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack)) :=
  iblpOmega.trans omegaBTBMS

/-- 三个同构逐点交换，三个原生位置的严格前段秩相等。 -/
theorem ranks (x : Beneath (fromLimit 0 [3,0,1,1,1])) :
    omegaBTBMS (iblpOmega x) = iblpBTBMS x ∧
    OmegaY.PTO.rho (iblpOmega x) = @Ordinal.typein _ _ (order_below address_path) x ∧
    @Ordinal.typein _ _ wellOrder3211 (iblpBTBMS x) = OmegaY.PTO.rho (iblpOmega x) := by
  letI := order_below address_path
  letI := wellOrder3211
  exact ⟨rfl, Ordinal.typein_apply iblpOmega.toInitialSeg x,
    Ordinal.typein_apply omegaBTBMS.toInitialSeg (iblpOmega x)⟩

/-- 固定五叶的逐层界，正参数从 1 开始。 -/
theorem sharp (K : ℕ) (k : 0 < K) :
    b K ≤ mu K 1 ∧ mu K 1 < R (op (F K) 8) ∧ R (op (F K) 8) < R (F K) ∧
    R (F K) < b (K+2) := (cuts K).sharp k

/-- 固定第 8 子项与单轮永久名序均在共同序型中共终。 -/
theorem cofinal :
    IsLUB (Set.range fun d => R (op (F (d+1)) 8)) OmegaY.PTO.omegaType ∧
    IsLUB (Set.range fun d => mu (d+1) 1) OmegaY.PTO.omegaType := by
  refine ⟨?_, R5TriTarget.one_lub⟩
  rw [equality, R5TriTarget.address]
  exact R5TriTarget.eight_lub

end R5TriFinal
