import R5ZPasteUpper

/-! 有限步的确定性反接检验。每一步在目标给出的上限内选首个足够大的展开。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open R5WReselectReview (Cut below)
open R5TriProbe (R)
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT
variable {x y : Cut} {d F G : Forest} {ws : List Forest}

def step (x : Cut) (n : ℕ) : Cut :=
  let f := (expand x.val.val n).getD Tree.empty
  have e : f = (R5PointAnchor.child x n).val.val := by simp [f,R5PointAnchor.expand]
  ⟨⟨f,e.symm ▸ (R5PointAnchor.child x n).val.property⟩,show f < R5WReselectReview.point.val by
    rw [e]; exact (R5PointAnchor.child x n).property⟩

theorem step_eq (x : Cut) (n : ℕ) : step x n = R5PointAnchor.child x n :=
  raw_injective (by change (expand x.val.val n).getD _ = _;rw [R5PointAnchor.expand];rfl)

theorem step_lt (h : F < x.val.val) (n : ℕ) : (step x n).val.val < x.val.val := by
  rw [step_eq];exact expand_lt (fun k => not_lt_empty_E5 _ (k ▸ h)) (std_inL x.val.property).1
    (std_inL x.val.property).2.1 (R5PointAnchor.expand x n)

def select (f : ℕ → Cut) (F : Forest) : ℕ → Cut :=
  Nat.rec (motive:=fun _ => Cut) (f 0) (fun n t => if F ≤ t.val.val then t else f (n+1))

theorem select_succ (f : ℕ → Cut) (F : Forest) (n : ℕ) : select f F (n+1) =
    if F ≤ (select f F n).val.val then select f F n else f (n+1) := rfl

theorem select_ge (f : ℕ → Cut) (F : Forest) (n : ℕ) (h : F ≤ (f n).val.val) :
    F ≤ (select f F n).val.val := by
  cases n with
  | zero => exact h
  | succ n => rw [select_succ];split <;> assumption

theorem select_lt (h : F < x.val.val) (n : ℕ) : (select (step x) F n).val.val < x.val.val := by
  induction n with
  | zero => exact step_lt h _
  | succ n ih => rw [select_succ];split;exact ih;exact step_lt h _

def land (F : Forest) : Cut → Cut :=
  R5WEqualityWindow.orderF.wf.fix (C:=fun _ => Cut) (fun x rec =>
    if h : F < x.val.val then rec (select (step x) F (mu F + 1)) (select_lt h _) else x)

theorem land_eq (F : Forest) (x : Cut) : land F x =
    if F < x.val.val then land F (select (step x) F (mu F + 1)) else x := by
  rw [land,WellFounded.fix_eq];split <;> simp_all

theorem landed (F : Forest) (x : Cut) : (land F x).val.val ≤ F := by
  induction x using R5WEqualityWindow.orderF.wf.induction with
  | h x ih =>
    rw [land_eq];split
    · next k => exact ih _ (select_lt k _)
    next k => exact not_lt.mp k

theorem land_iff (F : Forest) (x : Cut) : (land F x).val.val = F ↔ Native F ∧ F ≤ x.val.val := by
  induction x using R5WEqualityWindow.orderF.wf.induction with
  | h x ih =>
    rw [land_eq];split
    · next k =>
      rw [ih _ (select_lt k _)]
      refine and_congr_right fun t => iff_of_true ?_ k.le
      obtain ⟨y,rfl⟩ := t
      obtain ⟨_,e,b,_⟩ := R4Forest.uniform y.val.property (std_inL x.val.property) k le_rfl
      rw [R5PointAnchor.expand] at e
      apply select_ge
      rw [step_eq,Option.some.inj e];exact b
    next k => exact ⟨fun v => ⟨⟨x,v.symm⟩,v.ge⟩,fun h => (not_lt.mp k).antisymm h.2⟩

def checkFrom (F : Forest) (x : Cut) := decide ((land F x).val.val = F)

def check (F : Forest) := checkFrom F (select R5TriProbe.node F (mu F + 2))

theorem check_iff : check F = true ↔ Native F := by
  rw [check,checkFrom,decide_eq_true_eq,land_iff]
  refine and_iff_left_of_imp fun h => ?_
  obtain ⟨x,rfl⟩ := h
  apply select_ge
  obtain ⟨k,_,b,t⟩ := R5TriProbe.cofinal_L x
  exact (le_of_lt t).trans (le_of_not_gt fun u => (R5TriProbe.increasing_L.monotone b).not_gt
    ((R5TriProbe.compare _ _).mpr u))

theorem image_iff : Image (d :: ws) ↔ Word (d :: ws) ∧ Desc (d :: ws) ∧
    Strong (support d) ∧ doubleRoot ∉ (support d).cols ∧ lift (support d) ≤ d ∧
    check (joinLetters (d :: ws)) = true := by rw [check_iff,image_checked]

def plain (F : Forest) := F.cols.head? = some [] ∧ [] ∉ F.cols.tail ∧ lowRoot ∉ F.cols

theorem plain_iff : plain F ↔ Strong F := by
  rw [plain,Strong,R5Global.Level.RawClean,R4Validity.columns,← List.map_tail,List.head?_map]
  have u : TBMS.Native.Column.nil ∈ F.cols.tail.map R4Validity.col ↔ [] ∈ F.cols.tail := by
    rw [List.mem_map];simp only [R4Validity.col_nil,exists_eq_right]
  rw [u,Option.map_eq_some_iff]
  simp [R4Validity.col_nil,and_assoc]

instance block_decision (d : Forest) : Decidable (DoubleBlock d) := by unfold DoubleBlock;infer_instance
instance word_decision (w : List Forest) : Decidable (Word w) := by unfold Word;infer_instance
instance order_decision (w : List Forest) : Decidable (Desc w) := by unfold Desc;infer_instance
instance plain_decision (F : Forest) : Decidable (plain F) := by unfold plain;infer_instance

def accepts : List Forest → Bool
  | [] => false
  | d :: ds => decide (Word (d :: ds) ∧ Desc (d :: ds) ∧ plain (support d) ∧
      doubleRoot ∉ (support d).cols ∧ lift (support d) ≤ d) && check (joinLetters (d :: ds))

theorem accepts_iff : accepts ws = true ↔ Image ws := by
  cases ws with
  | nil =>
    refine iff_of_false (by decide) ?_
    rintro ⟨x,l,e⟩
    rw [scan_letters ((strong_raw _).mp l.1).1] at e
    exact letters_nonempty l e
  | cons d ds => rw [accepts,Bool.and_eq_true,decide_eq_true_eq,plain_iff,image_iff];tauto
end R5ZPaste
