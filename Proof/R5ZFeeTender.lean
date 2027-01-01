import R5ZFeeGroup
/-! §7.3 在真实最高要求上按四种末笔读取紧后孩子。只有未满主点和已饱和点需要各自的私人后续。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table
open Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m q x i k : ℕ} {R : Receipts α} {X Y : List ℕ} {ok ok' : Addr → Prop}
  {P W : List (Letter α)} {D : List (Slot α)}

def laterCharge (R : Receipts α) (A : Table) (x : ℕ) (ok : Addr → Prop) :=
  R.paid A x ok (trace_exists (A.fits x) ok x).choose

theorem later_charge (R : Receipts α) (s : Trace (col A x) x ok X) :
    laterCharge R A x ok = R.paid A x ok X := by
  obtain ⟨w,_,u⟩ := trace_unique (n:=x) (ok:=ok) (A.fits x)
  rw [laterCharge,u _ (trace_exists (A.fits x) ok x).choose_spec,u _ s]

theorem same_sieve (R : Receipts α) (s : Trace (col A x) x ok X)
    (e : ∀ ⦃h i⦄, A h i x → (ok h ↔ ok' h)) :
    Trace (col A x) x ok' X ∧ R.paid A x ok X = R.paid A x ok' X := by
  induction s generalizing ok' with
  | nil n => exact ⟨.nil (fun ⦃_ _⦄ t l y => n t ((e y).mpr l) y),rfl⟩
  | @cons ok i h X a _ ih =>
    have a' : Head (col A x) ok' x i h := ⟨a.lt,(e a.bit).mp a.allow,a.bit,
      fun ⦃_ _⦄ u b v => a.last u ((e v).mpr b) v,fun ⦃_⦄ b v => a.least ((e v).mpr b) v⟩
    obtain ⟨t,y⟩ := ih (ok':=fun g => ok' g ∧ h < g) (fun ⦃_ _⦄ b => and_congr_left' (e b))
    refine ⟨.cons a' t,?_⟩
    rw [Receipts.paid,head_pick (A.fits _) a,Receipts.paid,head_pick (A.fits _) a']
    simp only [y]

theorem after_band (R : Receipts α) (s : SlotMax A (r+1) r g) (l : H.tip r 0 ≤ g)
    (u : g < H) (v : Trace (col A (r+1)) (r+1) (H ≤ ·) X) :
    laterCharge R A (r+1) (g < ·) = R.paid A (r+1) (H ≤ ·) X := by
  have e : ∀ ⦃h i⦄, A h i (r+1) → (H ≤ h ↔ g < h) := by
    intro h i y
    refine ⟨fun h => u.trans_le h,fun z => le_of_not_gt fun t => ?_⟩
    rcases (Nat.lt_succ_iff.mp (Table.lt y)).eq_or_lt with rfl|k
    · exact z.not_ge (s.high y)
    have size := (Addr.size_eq (Table.pos y)).trans_le ((Table.le y).trans_lt k)
    exact z.not_ge ((Addr.lt_tip (Table.valid y) size t 0).le.trans l)
  obtain ⟨a,b⟩ := same_sieve R v e
  exact (later_charge R a).trans b.symm

/-- 原始续笔可被其后同父更高的字吸收。只限制最高纯件的出现位置。 -/
def Cap (n : ℕ) (W : List (Letter α)) (D : List (Slot α)) :=
  (∀ a ∈ W, a < pureFee n) ∨ ∃ Z, W = Z ++ [pureFee n] ∧ (∀ a ∈ Z, a < pureFee n) ∧ D = []

theorem stamp {K : α} (l : 0 < k) (y : Cap k W D) :
    Saturated K k (lowFee (k-1) K :: W) D := by
  refine ⟨l,List.mem_cons_self,?_⟩
  rcases y with v|⟨Z,rfl,z,n⟩
  · exact .inl (List.forall_mem_cons.mpr ⟨private_lt l _,v⟩)
  exact .inr ⟨_::Z,rfl,List.forall_mem_cons.mpr ⟨private_lt l _,z⟩,n⟩

def freePrefix (M : Sheet α) (A : Table) (r : ℕ) (g : Addr) := before M A (r+1) (low g r)

inductive Tender (R : Receipts α) (A : Table) (r : ℕ) (g : Addr) :
    List (Letter α) → List (Slot α) → Prop where
  | onward (e : Continued A (r+1) g) : Tender R A r g
    ((block A r (r+1)).map (chargedRow R.toSheet A (r+1))) (laterCharge R A (r+1) (g < ·))
  | zero (f : LastPaid A (r+1) r g) (z : g.deg = 0) : Tender R A r g
    (before R.toSheet A (r+1) g ++ [R.settleLow A (r+1) g]) []
  | bare {D : List (Slot α)} (f : LastPaid A (r+1) r g) (z : 0 < g.deg) (b : ¬ R.plus (r+1)) :
    Tender R A r g (freePrefix R.toSheet A r g ++ [R.issue A (r+1) (low g r)]) (reduce D)
  | full {W : List (Letter α)} {D : List (Slot α)} (f : LastPaid A (r+1) r g)
      (z : 0 < g.deg) (b : R.plus (r+1)) (s : Cap g.deg W D) :
    Tender R A r g (freePrefix R.toSheet A r g ++ R.issue A (r+1) (low g r) :: W) (reduce D)

theorem saturated_issue (s : SlotMax A (r+1) r g) (t : 0 < g.deg) (u : R.plus (r+1)) :
    R.issue A (r+1) (low g r) = lowFee (g.deg-1) (R.name r) := by
  rw [Sheet.issue,current_main s t]
  simp only [u,or_true,if_true,(low_paid s.bit t).2.2.1]

theorem Tender.upper (s : SlotMax A (r+1) r g) (v : Tender R A r g P D) (a : R.Siblings A) :
    reduce P ≤ reduce ((block A r (r+1)).map (chargedRow R.toSheet A (r+1))) := by
  cases v with
  | onward => exact le_rfl
  | zero f z =>
    rw [child_end s,List.map_append,List.map_singleton,reduce_split,reduce_split]
    change credit _ _ ≤ credit (reduce (before R.toSheet A (r+1) g)) _
    apply (credit_strict _).monotone
    simp only [reduce,credit_nil]
    rw [chargedRow,Sheet.nominal,if_pos z]
    exact consLe.mpr ((Sheet.settle_le a _ _).eq_or_lt.elim (fun e => .inr ⟨e,le_rfl⟩) Or.inl)
  | bare f z b =>
    rw [before_gross _ s z,reduce_split]
    apply (credit_strict _).monotone
    rw [Sheet.issue,current_main s z]
    exact (reduce_bound (List.forall_mem_singleton.mpr (private_lt z _))).le
  | full f z b t =>
    rw [before_gross _ s z,reduce_split,saturated_issue s z b]
    exact (credit_strict _).monotone (stamp z t).range.2.1
end
end R5Z.Fee
