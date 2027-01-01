import R5ZFeeExitAll
import R5ZFeeStarTrial
/-! 星号片的真实高段从门槛读起，允许整段为空，不要求预支已对齐。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
    {X : List ℕ} {ok : Addr → Prop} {L : List Row}
local notation "μ" => push q d

theorem trace_rows (t : Trace (col A x) x ok X) (o : L.Pairwise Asc)
    (k : ∀ a : Row, a ∈ L ↔ ok a.1 ∧ Pays (col A x) a.1 a.2) : L.map Prod.snd = X := by
  induction t generalizing L with
  | nil e =>
    have r : L = [] := List.eq_nil_iff_forall_not_mem.mpr (fun a y => by
      obtain ⟨h,v⟩ := (k a).mp y;exact e (Table.lt v.1) h v.1)
    rw [r];rfl
  | @cons ok i h X a _ ih =>
    cases L with
    | nil => exact (List.not_mem_nil ((k (h,i)).mpr ⟨a.allow,(a.first (A.fits _) le_rfl).1⟩)).elim
    | cons b L =>
      obtain ⟨rfl,y⟩ := row_head a o k
      rw [List.map_cons,ih (List.pairwise_cons.mp o).2 y]


def fromRow (H : Addr) (a : Row) := decide (H ≤ a.1)

theorem after_paid (R : Receipts α) (p : LastPaid A x m g) (l : H ≤ g) :
    laterCharge R A x (H ≤ ·) = credit (account (posted R.toSheet A x) mark
      ((rows A x).filter (fromRow H))) (ending R x m g) := by
  obtain ⟨X,t⟩ := trace_exists (A.fits x) (H ≤ ·) x
  have o := (rows_asc A x).filter (fromRow H)
  have e : ∀ a : Row, a ∈ (rows A x).filter (fromRow H) ↔ H ≤ a.1 ∧ Pays (col A x) a.1 a.2 := by
    intro a;rw [List.mem_filter,mem_rows,and_comm,fromRow,decide_eq_true_eq]
  rw [later_charge _ t,pay_split R p t l _ (trace_rows t o e) o e]

theorem after_shift (H : Addr) (y : Inputs A B q d x h R T f read) (s : Relabel f)
    (w : Window A B q d h) (c : CopyAt A B q d x)
    (l : x ≤ q+d) (u : T.Accepted B) (o : Monotone read) :
    laterCharge T B (x+d) (H.map (μ) ≤ ·) = (laterCharge R A x (H ≤ ·)).map (shift q d f) := by
  obtain ⟨m,g,p,_⟩ := lastPaid c.root.choose_spec
  have p' := (peak_iff c).mpr p
  have sm := shiftMono q d
  rcases le_or_gt H g with e|e
  · have cut : Closed q d (fromRow (H.map (μ))) := fun ⦃_ _⦄ a _ t =>
      decide_eq_true ((of_decide_eq_true t).trans a.cap)
    have rates := sheet_rates w c l u o y.active
    have eq : fromRow (H.map (μ)) ∘ move q d = fromRow H := by
      funext a;simp only [Function.comp_apply,fromRow,move,sm.le_iff_le]
    rw [after_paid T p' (sm.monotone e),after_paid R p e,
      rates.marked w c l (y.aligned s c) s.strict cut,eq,y.suffix s p,map_credit (shift_strict _ _ s.strict)]
  have t : Trace (col A x) x (H ≤ ·) [] := .nil fun ⦃_ _⦄ _ a b => e.not_ge (a.trans (p.high b))
  have t' : Trace (col B (x+d)) (x+d) (H.map (μ) ≤ ·) [] := .nil fun ⦃_ _⦄ _ a b =>
    (sm e).not_ge (a.trans (p'.high b))
  rw [later_charge _ t,later_charge _ t'];rfl
end
end R5Z.Fee
