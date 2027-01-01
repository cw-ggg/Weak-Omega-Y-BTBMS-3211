import R5ZFeeBoundaryRows
/-! 补全不改变实付。对真实上闭筛子逐行消去非公用发出者的补值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}

open OY.Projection
variable {K J : ℕ → Packet Word Word Word} {ok : Addr → Prop} {X : List ℕ}
local notation "S" => priceSheet A K
local notation "T" => priceSheet A J
local notation "L" => priceBook A K
local notation "V" => priceBook A J

def SameDue (A : Table) (K J : ℕ → Packet Word Word Word) (x : ℕ) :=
  ∀ ⦃m H⦄, LastPaid A x m H → 0 < H.deg →
    (priceBook A K).owed x m H = (priceBook A J).owed x m H

variable (s : Anchors A) (o : A.Ordered) (e : Safe A q K J)
include s o e

theorem equal_before (l0 : q < x) (z : A publicRow 2 x ∨ H ≤ secondRow) : before S A x H = before T A x H := by
  apply List.map_congr_left
  intro h r
  have a := row_bit.mp r
  simp only [chargedRow,Sheet.nominal,(rows_eq s o e l0 (z.imp_right (fun l => a.2.le.trans l)) a.1).1]

theorem equal_paid (l0 : q < x) (z : A publicRow 2 x) (k : SameDue A K J x) (t : Trace (col A x) x ok X)
    (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) : (L).paid A x ok X = (V).paid A x ok X := by
  induction t with
  | nil => rfl
  | @cons ok i h X a w ih =>
    have b := OY.Physical.head_pick (A.fits x) a
    by_cases y : X = []
    · subst X
      obtain ⟨g,f,_,p⟩ := trace_last (Trace.cons a w) u
      rw [Receipts.paid_last _ f,Receipts.paid_last _ f,Receipts.final,Receipts.final]
      split
      · exact congrArg (fun v => [mark i v]) (rows_eq s o e l0 (.inl z) p.paid.1).2
      next y => exact k p (Nat.pos_of_ne_zero y)
    rw [Receipts.paid_step _ b y,Receipts.paid_step _ b y,ih (fun ⦃_ _⦄ t v => ⟨u t.1 v,t.2.trans_le v⟩)]
    change credit [mark i ((S).nominal A x i h)] _ = credit [mark i ((T).nominal A x i h)] _
    simp only [Sheet.nominal,(rows_eq s o e l0 (.inl z) a.bit).1]

theorem equal_later (l0 : q < x) (z : A publicRow 2 x) (k : SameDue A K J x)
    (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) : laterCharge L A x ok = laterCharge V A x ok :=
  equal_paid s o e l0 z k (trace_exists (A.fits x) ok x).choose_spec u

end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
