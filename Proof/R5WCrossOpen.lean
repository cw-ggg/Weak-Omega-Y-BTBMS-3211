import R5WCrossOpenAudit
/-! 扩充预执行上实际余高及其双裸前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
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
variable (a₀ : R5WPrices.Audit R D P trim.alpha
    (R5WCrossStep.selected R names ad k (R5WCrossSize.rank R names p) h J adm)) (i : Fin (n+1))
include cert book old fall src pool top

local notation "addr" => R5WFreeze.address R H₀
local notation "idx" => finger R names ad k p h J adm a₀ i

theorem cut (z : (Y₀).Occ) {j : Num V} {c : C} (a : a₀.tails z i j = ↑c) :
    R5WLetterRows.Cut R (num H₀ (n-i.val)) (phys R (addr z.val.1))
      (height R (addr z.val.1) (idx z.val.1 z.val.2 j)) := by
  have spec := physical R names ad k p h J adm a₀ i z a
  obtain ⟨_,_,profile⟩ := R5WJoin.checked (M := M) names book old fall
  obtain ⟨_,_,_,_,_,_,_,test⟩ := R5WTapes.checked names book old fall src.marked
  have pick := picked z
  obtain ⟨v,g,l⟩ := R5WCrossStep.loaded ma ph (R5WChanges.present run₀ pick)
  rw [← R5WFreeze.address_eq R l] at l
  obtain ⟨val,m,s,_,⟨r,rl,e⟩,att,_⟩ := R5WCrossStep.layer_of ma ph run₀ src pool pick l
  let w := addr z.val.1
  have high : phys R w < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ val.2.1
  have row : get R s (phys R w) = head R w := att.2.2 _ val.2.1
  have h' := (test m).2.2.1 r rl
  simp only [e,R.left_pair,R.right_pair] at h'
  let t' := idx z.val.1 z.val.2 j
  have ok := h' _ high (R5WBranches.base_le R _ _).not_gt t' (by rw [row];exact spec.1)
  rw [row] at ok
  obtain ⟨b,_,shape,cut⟩ := ok
  have data := R5WCrossStep.old_price ma ph run₀ src pool profile cert pick
  let u := height R w t'
  have v : P.height z.val.1 t' ∈ Set.Ico (trim.alpha.cap b) (trim.alpha.cap (b+1)) := by
    rw [top.top,trim.cap_eq]
    change d.weight z.val.1 (R5WKeys.expr R u) ∈ _
    rcases R5WSmallLetters.view sound names d data.ordered (data.logged _ spec.1) shape with eq|q
    · change R5WKeys.expr R u = _ at eq
      rw [eq,R5WPrices.cap_equal sound names d z.val.1 (OldInduction.old H₀ R.zero)]
      exact ⟨le_rfl,R5WPrices.increasing _ _ (Nat.lt_succ_self _)⟩
    exact ⟨q.lo.le,q.hi⟩
  have eq : b = n-i.val := by
    have ab := trim.alpha.strict.lt_iff_lt.mp (v.1.trans_lt spec.2.2.1.2)
    have ba := trim.alpha.strict.lt_iff_lt.mp (spec.2.2.1.1.trans_lt v.2)
    omega
  rw [R5WLetterRows.lit_num R names,eq] at cut
  exact cut

/-- 一次实出现给出一张旧图，含其中每个开格的同名首切付款。 -/
theorem used_row (read : R5WKeys.Reads R P k) {L : Type} [LinearOrder L]
    {key : Old V → L} {q : Ranking H₀} (chosen : R5WCrossSize.Chosen R names ad k p h J adm f key q)
    {c : C} (use : Used a₀ i c) :
    ∃ o : (Y₀).Occ, ∃ j v, a₀.tails o i j = ↑c ∧
    let z := addr o.val.1
    let w := idx o.val.1 o.val.2 j
    let e := num H₀ (n-i.val)
    let q := input R z w v e
    Frame R z w v ∧ R5WLetterRows.Cut R e (phys R z) (height R z w) ∧
    ∃ g : Old V, Graph.OnDomain (part V) g (numeral H₀ (R5WLetterRows.count R q)) ∧
    ∀ r, r < R5WLetterRows.count R q → ∃ y, R5WDescent.At H₀ g r y ∧
      Store R H₀ o.val.1 (numeral H₀ (child R q r)) y ∧
      ∀ b, Reply R (get R (height R z w) (R5WLetterRows.pos R q r)) b →
        b < phys R z ∧ Bill R names ad k p h J adm o.val.1 b (child R q r) y := by
  have pay : Opens R names ad k p h J adm := opens R names ad k p h J adm cert book old fall src pool top read chosen
  obtain ⟨o,j,atC⟩ := use
  have pick := picked o
  obtain ⟨_,_,l⟩ := R5WCrossStep.loaded ma ph (R5WChanges.present run₀ pick)
  rw [← R5WFreeze.address_eq R l] at l
  have hi := (physical R names ad k p h J adm a₀ i o atC).1
  obtain ⟨v,a⟩ := R5WCrossStep.frame ma ph run₀ src pool pick l hi
  refine ⟨o,j,v,atC,?_⟩
  intro z w e q
  have cap := cut R names ad k p h J adm cert book old fall src pool top sound trim a₀ i o atC
  obtain ⟨G⟩ := R5WBlocks.Scan.grid (H := H₀) R5WLetterRows.scan R5WLetterRows.width R names
    R5WLetterRows.width_pr
  obtain ⟨g,_,dom,ok⟩ := R5WLetterRows.build R names G (fun b r => R5WCrossStep.exactSlot ma ph run₀ b r pick) q
  refine ⟨a,cap,g,dom,?_⟩
  intro r hr
  obtain ⟨y,entry,store⟩ := ok r hr
  refine ⟨y,entry,store,?_⟩
  intro b reply
  have root := R5WLetterRows.atRoot R hr
  obtain ⟨bare,rest⟩ := cap.2.2.2 _ root.2.1 root.1 root.2.2
  obtain ⟨_,par⟩ := reply.resolve_right (fun h => h.1 bare)
  obtain ⟨b',early,other⟩ := rest.resolve_left (fun h => par.1.ne h.symm)
  have lt : b < phys R z := (first_eq R par other).trans_lt early
  exact ⟨lt,pay pick l hi a hr reply lt store⟩
end
end R5WCrossOpen
