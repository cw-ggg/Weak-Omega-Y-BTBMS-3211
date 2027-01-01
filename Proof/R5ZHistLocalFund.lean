import R5ZHistLocalMinCost
/-! 高额首段的每件真实价都闭合，搬到栈上的较后位置仍闭合。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

def budget (x : ℕ) (a : Column) := max two (firstBill x a)

structure Funded (A : Stack) (Q : List Key) : Prop where
  sorted : Noninc Q
  low : two ≤ Q
  items : ∀ v ∈ Q, ∀ S, A <+: S → ∀ c, ∃ F, v = relKey S.length F ∧ Sealed (S ++ [c]) F

theorem Funded.extend (h : Funded A Q) (le : A <+: B) : Funded B Q :=
  ⟨h.sorted,h.low,fun v m _ e c => h.items v m _ (le.trans e) c⟩

theorem Funded.stable (h : Funded A Q) : ∀ z, A.length ≤ z → ∀ d, fees z d Q = Q := by
  intro z l d
  apply early_fixed d l
  intro v m
  obtain ⟨F,e,_⟩ := h.items v m _ (List.prefix_refl _) []
  exact ⟨_,e⟩

theorem funded_two (A : Stack) : Funded A two := by
  refine ⟨by simp [Noninc,two],le_rfl,?_⟩
  intro v m S _ c
  have e : v = Tree.empty := by simpa [two] using m
  exact ⟨Tree.empty,e,seal_empty _⟩

theorem first_sorted (n : Noninc (tokens (priceRow (x+1) a))) : Noninc (firstBill x a) :=
  bill_sorted n (full_bill _ _)

theorem first_send (n : Noninc (tokens (priceRow (x+1) a))) (big : two < firstBill x a) :
    PhysBT.send (priceRow (x+1) a) two = some x := by
  have e : amount (bill x (firstBill x a)) = firstBill x a := by
    rw [amount,keys_bill,nu_of_noninc (first_sorted n)]
  obtain ⟨R,h⟩ := (show bill x (firstBill x a) <+: priceRow (x+1) a from full_bill _ _)
  rw [PhysBT.send,if_neg (lt_irrefl _),BT.g,rest,List.head?_drop,← h]
  apply bill_at
  let W := bill x (firstBill x a) ++ R
  by_contra! ge
  have y : (bill x (firstBill x a)).length ≤ pos W two := by rw [bill,List.length_map];exact ge
  have u := (cutQuery_mono (keys W) y).trans (cursor_spec (keys W) two (by simp [two])).1
  rw [cutQuery,← keys_length (bill x (firstBill x a))] at u
  unfold W at u
  rw [keys_append,List.take_left] at u
  exact big.not_ge (e.symm.trans_le u)

theorem funded_first (pub : Public A x) (len : A.length=x+1)
    (n : Noninc (tokens (priceRow (x+1) a))) (sl : Slots A a) : Funded A (budget x a) := by
  rcases le_or_gt (firstBill x a) two with l|l
  · rw [budget,max_eq_left l];exact funded_two _
  rw [budget,max_eq_right l.le]
  have p : Public (A ++ [a]) A.length := by
    refine .next (show x < A.length by omega) ?_ ((Agree.refl _).public_tail (by omega) pub _)
    rw [PhysBT.read,read_prefix (List.prefix_refl _),len];exact first_send n l
  refine ⟨first_sorted n,l.le,?_⟩
  intro v m S f c
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,y,rfl⟩ := List.mem_map.mp ((List.takeWhile_prefix _).subset h)
  refine ⟨_,?_,sealed_upper p (sl _ y) f c⟩
  rw [← len]
  have k := relKey_shift A.length (S.length-A.length) 1 A.length le_rfl g.2
  rw [one_mul,Nat.add_sub_of_le f.length_le,kappa_fix _ _ _ _ le_rfl] at k
  exact k.symm

theorem budget_mono (e : Earlier (x+1) b) (h : single a ≤ single b) : budget x a ≤ budget x b :=
  max_le_max_left _ (first_mono e h)

theorem bill_shift (h : w ≤ x) (d : ℕ) (a : Column) :
    firstBill (x+d) (move w d a) = fees w d (firstBill x a) := by
  have m := moved_inner d (h.trans (Nat.le_succ _)) a
  unfold PhysBT.row at m
  rw [show x.succ+d = x+d+1 by omega] at m
  rw [firstBill,firstBill,m]
  generalize priceRow (x+1) a = R
  induction R with
  | nil => rfl
  | cons b R ih =>
    have r : (stepSlot w d b).1 = x+d ↔ b.1 = x := by
      change shiftVal w d b.1 = x+d ↔ _
      rw [← show shiftVal w d x = x+d by rw [shiftVal,if_pos h]]
      exact (ker_shiftVal_strictMono w d).injective.eq_iff
    simp only [moved,List.map_cons,List.takeWhile_cons,beq_iff_eq,r] at ih ⊢
    split
    · exact congrArg ((kappa w d 1 b.2) :: ·) ih
    rfl

theorem budget_shift (h : w ≤ x) (d : ℕ) (a : Column) :
    budget (x+d) (move w d a) = fees w d (budget x a) := by
  have mon : Monotone (fees w d) := (show StrictMono (fees w d) from fun _ _ z => (fees_lt _ _ _ _).mpr z).monotone
  rw [budget,budget,bill_shift h,mon.map_max,fees_two]

end R5Z.HistLocal
