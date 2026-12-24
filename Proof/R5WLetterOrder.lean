import R5WLetterOrderTransfer
import R5WLetterPayCases
/-! 实际选择的行给出 Blocks。支付条件沿用原实址和原首切的登记要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WLetterOrder
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic R5WChoose
open R5WInternal R5WPool R5WBranches R5WCode R5WHistory R5KProgram R5WRebase R5WGoodPart
open R5WLetterRows (Data Located)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {n : Nat} {D : Decoder n} {Q : Extra n} {R : RawModel (Tests V)}
  {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : R5WJoin.Request M R D (query D Q) A₀)
  (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i))
  (u : Fin (n+1)) (B : Data X u) (l : Located X u B)
local notation "H₀" => M.toHeadData
local notation "Z₀" => X.pre.raw X.pre.first
local notation "T₀" => R5WBlocks.pool R X.d H₀ X.key X.r
local notation "pick₀" => X.pre.picked (view V (Classical.choose (execute M X.pre))) X.pre.first

include fall in
theorem tested : ∀ i, R5WLetterRows.Check R n (X.d i) := by
  obtain ⟨_,_,_,_,_,_,_,p⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  exact fun i => (p i).2.2.1

def blocks : Blocks H₀ Z₀ T₀ (Used X.audit u) X.letters.code := by
  have actual := fun c h => (of_located X u B (tested X fall) l (c := c) h).some
  have film := (R5WTapes.checked X.names X.history X.old fall X.src.marked).2.1
  refine ⟨B.row,B.len,B.kid,B.tag,B.low,B.read,B.dom,B.atKid,same X,test X,?_,?_,?_⟩
  · exact fun c d hc hd _ => equalAt film (actual c hc) (actual d hd)
  · intro K c hc i j le hj
    unfold K
    have ij : i ≤ j := le_of_not_gt (fun t => @not_lt_of_ge (Num V) (numOrder H₀).toPreorder _ _ le ((R5WKeys.num_order X.names _ _ R.less).mpr t))
    rw [B.tag_eq]
    exact weak fall (actual c hc) ij ((R5WKeys.num_order X.names _ _ R.less).mp hj)
  intro K c d hc hd lt
  unfold K
  rw [B.tag_eq]
  obtain ⟨i,hi,pre,diff⟩ := (actual d hd).split (actual c hc) fall lt
  refine ⟨i,(R5WKeys.num_order X.names _ _ R.less).mpr hi,?_,fun h => diff ((R5WKeys.num_order X.names _ _ R.less).mp h)⟩
  intro j hj
  obtain ⟨a,b,w⟩ := pre j ((R5WKeys.num_order X.names _ _ R.less).mp hj)
  exact ⟨(R5WKeys.num_order X.names _ _ R.less).mpr a,(R5WKeys.num_order X.names _ _ R.less).mpr b,w⟩

theorem payments : Payments (blocks X fall u B l) (Set.range X.u) pick₀ ↔ R5WLetterPay.Checks X u B :=
  R5WLetterPay.payments_iff X u B l _ rfl rfl rfl

include fall l in
theorem decomposition (pay : R5WLetterPay.Checks X u B) : X.Decomposition u :=
  ⟨blocks X fall u B l,(payments X fall u B l).mpr pay⟩

include fall l in
theorem last (ends : R5WLetterPay.Ends X u B) : X.Decomposition u :=
  decomposition X fall u B l (R5WLetterPay.checks_last X u B ends)

include fall in
theorem actual (early : X.Early) : ∃ B : Data X u, ∃ l : Located X u B,
    R5WLetterRows.PhysicalRows X u B ∧
    (Payments (blocks X fall u B l) (Set.range X.u) pick₀ ↔ R5WLetterPay.Checks X u B) ∧
    (R5WLetterPay.Checks X u B → X.Decomposition u) := by
  obtain ⟨B,l⟩ := R5WLetterRows.rows X u early
  exact ⟨B,l,R5WLetterRows.physicalRows X u (tested X fall) l,payments X fall u B l,decomposition X fall u B l⟩
end
end R5WLetterOrder
