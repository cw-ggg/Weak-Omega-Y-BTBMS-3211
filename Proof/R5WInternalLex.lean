import R5WInternalArray

/-! First difference in the arrays, with ordinary prefix smaller than extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WInternal
open R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode
noncomputable section

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m)

def First (r : N → N → Prop) (x y : N) :=
  ∃ i < len R y, Agree R x y i ∧ (i = len R x ∨ i < len R x ∧ r (get R x i) (get R y i))

def EntryLT (u v : N) := R.left u < R.left v ∨ R.left u = R.left v ∧
  W (indexOf D.compare.program) (R.right u) (R.right v)

def WordLT := First R (First R (EntryLT R D))

abbrev Rel := ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop},
  RawModel W → N → N → Prop

def Reads (r : Rel) := ∀ {f g : Raw.Func}, Raw.PR f → Raw.PR g →
  Raw.PRPred (fun A z => r A (f A z) (g A z))

theorem first_pr {r : Rel} (h : Reads r) : Reads (fun A => First A (r A)) := by
  intro f g a b
  have x := a.comp Raw.PR.id.left
  have y := b.comp Raw.PR.id.left
  have i := Raw.PR.id.right
  have diff := h (get_pr x i) (get_pr y i)
  refine (((agree_pr x y i).and ((i.eq (len_pr x)).or
    ((i.lt (len_pr x)).and diff))).exBound (len_pr b)).of_iff ?_
  intro N _ _ W A z
  simp only [First,A.left_pair,A.right_pair]

theorem word_pr : Reads (fun A => WordLT A D) := by
  apply first_pr
  apply first_pr
  intro f g a b
  exact (a.left.lt b.left).or ((a.left.eq b.left).and (call_pr _ D.compare.bounded a.right b.right))

section Standard
variable {α : Type} [Encodable α]

def AtList (r : Nat → Nat → Prop) (xs ys : List Nat) :=
  ∃ i < ys.length, (∀ j < i, xs.getD j 0 = ys.getD j 0) ∧
    (i = xs.length ∨ i < xs.length ∧ r (xs.getD i 0) (ys.getD i 0))

theorem at_cons (r : Nat → Nat → Prop) (a b : Nat) (xs ys : List Nat) :
    AtList r (a :: xs) (b :: ys) ↔ r a b ∨ a = b ∧ AtList r xs ys := by
  constructor
  · rintro ⟨i,hi,pre,di⟩
    cases i with
    | zero => exact .inl ((di.resolve_left (Nat.succ_ne_zero _).symm).2)
    | succ i =>
      refine .inr ⟨pre 0 (Nat.succ_pos i),i,Nat.lt_of_succ_lt_succ hi,
        fun j hj => pre (j+1) (Nat.succ_lt_succ hj),?_⟩
      exact di.imp Nat.succ.inj (fun d => ⟨Nat.lt_of_succ_lt_succ d.1,d.2⟩)
  · rintro (lt | ⟨rfl,i,hi,pre,di⟩)
    · exact ⟨0,Nat.succ_pos _,fun _ h => (Nat.not_lt_zero _ h).elim,.inr ⟨Nat.succ_pos _,lt⟩⟩
    · refine ⟨i+1,Nat.succ_lt_succ hi,?_,di.imp (congrArg Nat.succ)
        (fun d => ⟨Nat.succ_lt_succ d.1,d.2⟩)⟩
      rintro (_|j) hj
      · rfl
      · exact pre j (Nat.lt_of_succ_lt_succ hj)

theorem first_std {r : Nat → Nat → Prop} {f : α → α → Ordering}
    (e : ∀ a b, f a b = .eq ↔ a = b) (lt : ∀ a b, r (encode a) (encode b) ↔ f a b = .lt)
    {x y : Nat} {xs ys : List α} (hx : cells x = xs.map encode) (hy : cells y = ys.map encode) :
    First StdM r x y ↔ lexRun (xs.map f) ys = .lt := by
  simp only [First,Agree,len_std,get_std,hx,hy]
  change AtList r (xs.map encode) (ys.map encode) ↔ _
  clear hx hy
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [AtList,lexRun]
    | cons b ys => exact iff_of_true ⟨0,Nat.succ_pos _,fun _ h => (Nat.not_lt_zero _ h).elim,.inl rfl⟩ rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp [AtList,lexRun]
    | cons b ys =>
      simp only [List.map_cons,at_cons,lt,encode_injective.eq_iff,← e a b,ih,lexRun]
      cases f a b <;> simp

private theorem entry_eq (a b : Entry) : entryCmp a b = .eq ↔ a = b := by
  unfold entryCmp
  rw [Prod.ext_iff,← cmp_eq_iff,← Nat.compare_eq_eq]
  cases compare a.1 b.1 <;> simp

theorem entry_std (a b : Entry) : EntryLT StdM D (encode a) (encode b) ↔ entryCmp a b = .lt := by
  change EntryLT StdM D (StdM.pair a.1 (encode a.2)) (StdM.pair b.1 (encode b.2)) ↔ _
  simp only [EntryLT,StdM.left_pair,StdM.right_pair,D.compare.std,precedes,ofNat_encode,
    ExprLt,entryCmp,← Nat.compare_eq_eq,← Nat.compare_eq_lt]
  cases compare a.1 b.1 <;> simp

theorem column_std (a b : Column) : First StdM (EntryLT StdM D) (encode a) (encode b) ↔
    columnCmp a b = .lt := by
  rw [columnCmp,column_comparators]
  exact first_std entry_eq (entry_std D) (cells_col a) (cells_col b)

theorem word_std (x y : Nat) : WordLT StdM D x y ↔ precedes x y := by
  rw [precedes,ExprLt,TBMS.Native.cmp,expr_comparators]
  exact first_std columnCmp_eq_iff (column_std D) rfl rfl
end Standard
end
end R5WInternal
