import R5WCrossOpenFirst
/-! 扩充预执行上实际余高及其双裸前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace R5WCrossOpen
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WCode R5WHistory R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WFreeze (Keys Seed smallLt)
noncomputable section
variable {U K A B : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  (R : RawModel (Tests V)) [LinearOrder K] [LinearOrder A] [LinearOrder B]
  {n : ℕ} {M : Thin.Model true (n+1) V} {u : Num V → Old V}
  {Q : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J.admissible = Admissible M.toHeadData)
  {D : Decoder n} {f : Num V → Num V}
  {d : R5WKeys.TextOrder R M.toHeadData A} {P : R5WKeys.Parts M.toHeadData A B}
local notation "H₀" => M.toHeadData
local notation "S₀" => R5WCrossStep.bareSetup R names ad k (R5WCrossSize.rank R names p) h J adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)
open R5WFreeze (Load Slot phys)
open R5WLetterRows (Frame input Store child)
open R5WCrossStep (Below height)
open R5WTerminal (Chain CopyAt)
open R5WGoodPart (Used place upper live_iff)
local notation "r₀" => R5WCrossSize.rank R names p
local notation "Y₀" => R5WCrossStep.selected R names ad k r₀ h J adm
local notation "ma" => R5WCrossStep.bareMatch R names ad k r₀ h J adm
local notation "ph" => R5WKeys.barePhysical R names
local notation "run₀" => And.left (Classical.choose_spec (execute M S₀))
local notation "picked" => R5WCrossStep.sender R names ad k r₀ h J adm
variable {C : Type} [LinearOrder C] {T : BitTest (good n)} {E : Extra n} {t : Num V → Num V}
  (cert : Certified D T) (book : Book R M.toHeadData D (checks D E) f t)
  (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f)) (fall : ∀ i j, i < j → Earlier R (f j) (f i))
  (src : Source R D f) (pool : ∀ i, R5WBlocks.member M.toHeadData R f (u i))
  (top : R5WKeys.Complete R d P)
variable (sound : R5WPrices.Sound R D) (trim : R5WPrices.Trim d (R5WPrices.pureZero sound names) C)
include cert book old fall src pool top in
theorem audit : R5WPrices.Audit R D P trim.alpha (Y₀) := by
  obtain ⟨b,_,profile⟩ := R5WJoin.checked (M := M) names book old fall
  refine R5WPrices.audited sound names trim b top ?_ ?_ rfl
  · intro o
    exact R5WCrossStep.old_price ma ph run₀ src pool profile cert (picked o)
  intro o
  have v := (R5WChart.trim_iff (R5WFreeze.rows R names) S₀ g₀ _ _).mp o.property
  exact (R5WKeys.num_order names _ _ R.less).mp v.2.2

open Classical
variable {α : R5WPrices.Alphabet A C} (a₀ : R5WPrices.Audit R D P α (R5WCrossStep.selected R names ad k (R5WCrossSize.rank R names p) h J adm))
variable (i : Fin (n+1))
abbrev finger (r : Old V) (s j : Num V) := R5WPrices.index R D H₀ r (R.S s) (place a₀ i r s j)
theorem physical (z : (Y₀).Occ) {j : Num V} {c : C} (a : a₀.tails z i j = ↑c) :
    let t := finger R names ad k p h J adm a₀ i z.val.1 z.val.2 j
    t < R5WKeys.lengthAt R H₀ z.val.1 ∧
    R5WPrices.keep R D (R5WPrices.col R H₀ z.val.1) (R.S z.val.2) t ∧
    P.height z.val.1 t ∈ Set.Ico (α.cap (n-i.val)) (α.cap (n-i.val+1)) ∧
    α.strip (n-i.val) (P.height z.val.1 t) = c := by
  have hi := upper a₀ i z j
  have lo := (live_iff a₀ i z j).mp (by rw [a];exact WithBot.coe_ne_bot)
  change α.extract (n-i.val) (R5WGoodPart.rawAt a₀ i z.val.1 z.val.2 j) = ↑c at a
  rw [R5WPrices.Alphabet.extract,if_pos lo] at a
  simp only [R5WGoodPart.rawAt,R5WPrices.form] at lo hi a
  split at lo <;> rename_i l
  · rw [if_pos l] at hi a
    unfold R5WPrices.size at l
    have t := (R5WPrices.pos R D l).choose_spec
    have bound := (R5WKeys.num_order names _ _ R.less).mp z.property.2
    have e : (Y₀).len z.val.1 ≤ R5WKeys.lengthAt R H₀ z.val.1 := by
      have g := (R5WChart.trim_iff (R5WFreeze.rows R names) S₀ g₀ _ _).mp z.property
      change (if R5WChart.pickedAt S₀ g₀ z.val.1 then _ else _) ≤ _
      rw [if_pos g.1];exact le_rfl
    refine ⟨?_,?_,⟨WithBot.coe_le_coe.mp lo,WithBot.coe_lt_coe.mp hi⟩,WithBot.coe_eq_coe.mp a⟩
    · rw [finger,R5WPrices.index,dif_pos l]
      exact t.1.trans_le ((R5WBlocks.next R).mpr (bound.trans_le e))
    rw [finger,R5WPrices.index,dif_pos l];exact t.2.1
  exact (WithBot.not_coe_le_bot _ lo).elim
end
end R5WCrossOpen
