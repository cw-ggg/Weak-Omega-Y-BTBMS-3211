import R5ZFeeHighMove
/-! 紧后孩子继续付款。按首段真实父号取价，在该父的最高地址之后移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
local notation "μ" => push q d

def overRow (H : Addr) (a : Row) := decide (H < a.1)

theorem more_paid (R : Receipts α) (p : LastPaid A x m g) (l : H < g) :
    laterCharge R A x (H < ·) = credit (account (posted R.toSheet A x) mark
      ((rows A x).filter (overRow H))) (ending R x m g) := by
  obtain ⟨X,t⟩ := trace_exists (A.fits x) (H < ·) x
  have o := (rows_asc A x).filter (overRow H)
  have e : ∀ a : Row, a ∈ (rows A x).filter (overRow H) ↔ H < a.1 ∧ Pays (col A x) a.1 a.2 := by
    intro a;rw [List.mem_filter,mem_rows,and_comm,overRow,decide_eq_true_eq]
  rw [later_charge _ t,pay_split R p t l _ (trace_rows t o e) o e]

theorem more_shift (p : Pricing A B q d h R T f read) (y : Inputs A B q d x h R T f read)
    (c : CopyAt A B q d x) (l : x ≤ q+d) (u : Continued A x H) :
    laterCharge T B (x+d) (H.map (μ) < ·) = (laterCharge R A x (H < ·)).map (shift q d f) := by
  obtain ⟨_,_,e,a⟩ := u
  obtain ⟨m,g,k,_⟩ := lastPaid a
  have t := e.trans_le (k.high a)
  have k' := (peak_iff c).mpr k
  have s := p.localFee.rename
  have sm := shiftMono q d
  have cut : Closed q d (overRow (H.map (μ))) := fun ⦃_ _⦄ z _ t =>
    decide_eq_true ((of_decide_eq_true t).trans_le z.cap)
  have rates := sheet_rates p.copy c l p.accept p.order y.active
  have eq : overRow (H.map (μ)) ∘ move q d = overRow H := by
    funext a;simp only [Function.comp_apply,overRow,move,sm.lt_iff_lt]
  rw [more_paid T k' (sm t),more_paid R k t,
    rates.marked p.copy c l (y.aligned s c) s.strict cut,eq,y.suffix s k,map_credit (shift_strict _ _ s.strict)]

def cashAt (M : Sheet α) (A : Table) (x : ℕ) (L : List Row) :=
  account (posted M A x) (fun _ => id) L

theorem normal_at (M : Sheet α) (L : List Row) (u : ∀ i ∈ L, ¬ LastPaid A x i.2 i.1) :
    cashAt M A x L = reduce ((L.map Prod.fst).map (chargedRow M A x)) := by
  unfold cashAt account
  congr 1
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,ih (fun i h => u _ (List.mem_cons_of_mem _ h)),posted,if_neg (u _ List.mem_cons_self)];rfl

def parentRows (A : Table) (r x : ℕ) := (rows A x).filter (fun a => decide (a.2 = r))

theorem ongoing (M : Sheet α) (s : SlotMax A x r g) (u : Continued A x g) :
    cashAt M A x (parentRows A r x) = reduce ((block A r x).map (chargedRow M A x)) := by
  obtain ⟨i,h,t,y⟩ := u
  refine normal_at M _ ?_
  intro a e b
  obtain ⟨v,l⟩ := List.mem_filter.mp e
  exact t.not_ge ((b.high y).trans (s.high ((of_decide_eq_true l) ▸ (mem_rows.mp v).1)))

theorem same_parent (p : Pricing A B q d h R T f read) (c : CopyAt A B q d x) (l : x ≤ q+d)
    (k : q ≤ r) : cashAt T.toSheet B (x+d) (parentRows B (r+d) (x+d)) =
      (cashAt R.toSheet A x (parentRows A r x)).map (letter f) := by
  have z := sheet_rates p.copy c l p.accept p.order (fun ⦃_ _ _ _ _⦄ => p.current c l)
  let u := fun i => decide (i = μ r)
  have y := z.amount p.copy c l (p.aligned c l) p.localFee.rename.strict (parent_closed u)
  have e : (fun a : Row => u a.2) ∘ move q d = (fun a => decide (a.2 = r)) := by
    funext a;simp [u,move,(pushMono q d).injective.eq_iff]
  rw [e] at y
  rw [parentRows,← push_right k (d:=d)];exact y
end
end R5Z.Fee
