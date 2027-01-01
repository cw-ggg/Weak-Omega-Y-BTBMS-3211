import R5ZFeeActiveFlat
/-! 低行按地址对齐，原生逐行槽在同额查询后恰留下严格高段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}
open OY.Projection OY.Physical
variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {b : Addr}

def baseRows (A : Table) (x : ℕ) (b : Addr) := (FeeStar.rows A x).filter fun a => decide (a.1 ≤ b)

theorem split_rows (A : Table) (x : ℕ) (b : Addr) :
    FeeStar.rows A x = baseRows A x b ++ (FeeStar.rows A x).filter (overRow b) := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply (rows_asc A x).eq_of_mem_iff
  · refine List.pairwise_append.mpr ⟨(rows_asc A x).filter _,(rows_asc A x).filter _,?_⟩
    intro a z c w
    exact (of_decide_eq_true (List.mem_filter.mp z).2).trans_lt (of_decide_eq_true (List.mem_filter.mp w).2)
  intro a
  simp only [List.mem_append,baseRows,List.mem_filter,overRow,decide_eq_true_eq,← and_or_left]
  exact (and_iff_left (le_or_gt a.1 b)).symm

theorem base_addr (A : Table) (x : ℕ) (b h : Addr) :
    h ∈ (baseRows A x b).map Prod.fst ↔ h ≤ b ∧ A h h.q x := by
  constructor
  · intro z
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp z
    obtain ⟨v,w⟩ := List.mem_filter.mp u
    exact ⟨of_decide_eq_true w,Table.root (mem_rows.mp v).1⟩
  rintro ⟨l,t⟩
  obtain ⟨m,_,p,w⟩ := last_on (P:=fun i => A h i x) ⟨_,Table.lt t,t⟩
  exact List.mem_map.mpr ⟨(h,m),List.mem_filter.mpr ⟨mem_rows.mpr ⟨p,
    fun ⦃_⦄ b => w _ (Table.lt b) b⟩,decide_eq_true l⟩,rfl⟩

theorem base_eq (s : Flat A x) (p : PeakLate A q x v b) (l : b.q < y) (e : SameLow (col A x) (col A y) b y) :
    (baseRows A x b).map Prod.fst = (baseRows A y b).map Prod.fst := by
  have w : ∀ z, ((baseRows A z b).map Prod.fst).Pairwise (· < ·) := fun z =>
    List.pairwise_map.mpr ((rows_asc A z).filter _)
  apply (w x).eq_of_mem_iff (w y)
  intro h;rw [base_addr,base_addr]
  exact ⟨fun ⟨a,t⟩ => ⟨a,(e ((s.index le_rfl t p.paid.1 a).trans_lt l) a).mp t⟩,
    fun ⟨a,t⟩ => ⟨a,(e (Table.lt t) a).mpr t⟩⟩

def baseSlots (_R : Receipts α) (A : Table) (x : ℕ) (b : Addr) : List (Slot α) :=
  (baseRows A x b).map (fun a => mark a.2 (pureFee 0))

theorem late_slots (t : Plain R A x) (p : PeakLate A q x v b) : later q (total R A x) = baseSlots R A x b := by
  rw [t.whole,later,List.filter_map,baseSlots,baseRows]
  congr 1
  apply List.filter_congr
  intro a z
  have k := mem_rows.mp z
  change decide (q ≤ a.2) = decide (a.1 ≤ b)
  exact decide_eq_decide.mpr ⟨fun y => p.high y k.1, fun w => p.late.trans (payer_antitone (A.fits x) k p.paid w)⟩

theorem base_cost (R : Receipts α) (A : Table) (y : ℕ) (b : Addr) :
    (baseSlots R A y b).map cost = ((baseRows A y b).map Prod.fst).map (fun _ => pureFee 0) := by
  rw [baseSlots,List.map_map,List.map_map];rfl

theorem Plain.split (t : Plain R A y) (b : Addr) :
    total R A y = baseSlots R A y b ++ laterCharge R A y (b < ·) := by
  obtain ⟨U,r⟩ := trace_exists (A.fits y) (b < ·) y
  have v := trace_rows r ((rows_asc A y).filter (overRow b)) (by
    intro a;rw [List.mem_filter,mem_rows,overRow,decide_eq_true_eq,and_comm])
  rw [t.whole,split_rows A y b,List.map_append,t.more r,← v,List.map_map];rfl

omit [OrderBot α] in
theorem scan_exact {P T : List (Slot α)} : Physical.scan (amount P) [] (P ++ T) = T := by
  rw [scan_prefix (P:=P) (R:=[]) (W:=amount P) le_rfl]
  cases T with
  | nil => rfl
  | cons a T => rw [← amount,Physical.scan,if_neg (credit_pos (amount P) (cost a)).not_ge]

theorem rest_eq (s : Flat A x) (t : Plain R A x) (p : PeakLate A q x v b) (l : b.q < y)
    (u : y < x) (e : SameLow (col A x) (col A y) b y) (active : ℕ → Prop) :
    (query (total R A) active (face R A q x)).rest y = laterCharge R A y (b < ·) := by
  have z : face R A q x = amount (baseSlots R A y b) := by
    rw [face,late_slots t p,amount,base_cost,base_eq s p l e,amount,base_cost]
  change Physical.scan _ [] _ = _
  rw [z,(s.plain R u).split b,scan_exact]
end
end R5Z.Fee.Pieces.Forest.Active
