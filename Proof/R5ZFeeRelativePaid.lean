import R5ZFeeRelativeSheet
/-! 补全不改变实付。对真实上闭筛子逐行消去非公用发出者的补值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative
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

variable (s : Anchors A) (o : A.Ordered) (e : ∀ i, A publicRow 2 i → K i = J i)
include s o e

theorem equal_rows (z : A publicRow 2 x ∨ h ≤ secondRow) (a : A h i x) :
    (S).old A x h = (T).old A x h ∧ (S).settleLow A x h = (T).settleLow A x h := by
  rcases z with y|y
  · exact same_rows s o e y a
  have l : h.q < 2 := by rcases s.low o a y with rfl|rfl <;> decide
  have w := same_issue (h:=h) s o e (fun j => (l.not_ge j).elim)
  simp only [Sheet.old,Sheet.settleLow]
  cases cover A h.q x with
  | none => exact ⟨rfl,rfl⟩
  | some f => simp only [w,and_self]

theorem equal_before (z : A publicRow 2 x ∨ H ≤ secondRow) : before S A x H = before T A x H := by
  apply List.map_congr_left
  intro h r
  have a := row_bit.mp r
  simp only [chargedRow,Sheet.nominal,(equal_rows s o e (z.imp_right (fun l => a.2.le.trans l)) a.1).1]

theorem equal_paid (z : A publicRow 2 x) (k : SameDue A K J x) (t : Trace (col A x) x ok X)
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
      · exact congrArg (fun v => [mark i v]) (same_rows s o e z p.paid.1).2
      next y => exact k p (Nat.pos_of_ne_zero y)
    rw [Receipts.paid_step _ b y,Receipts.paid_step _ b y,ih (fun ⦃_ _⦄ t v => ⟨u t.1 v,t.2.trans_le v⟩)]
    change credit [mark i ((S).nominal A x i h)] _ = credit [mark i ((T).nominal A x i h)] _
    simp only [Sheet.nominal,(same_rows s o e z a.bit).1]

theorem equal_later (z : A publicRow 2 x) (k : SameDue A K J x)
    (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) : laterCharge L A x ok = laterCharge V A x ok :=
  equal_paid s o e z k (trace_exists (A.fits x) ok x).choose_spec u

omit e in
theorem low_out (K : ℕ → Packet Word Word Word) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : SlotMax A (r+1) r g) (h : g ≤ secondRow) (c : Continued A (r+1) g) :
    (priceBook A K).owed r m H = [mark m (pureFee 0)] := by
  have u : A.BelowCol r (r+1) := ⟨_,a.bit⟩
  have v := (slotMax u).choose_spec
  have eq := le_antisymm (a.high v.bit) (v.high a.bit)
  apply Advance.due_low
  rw [priceBook,compute,step]
  simp only [dif_pos u,eq]
  simp only [close,if_pos c]
  exact below_bound (priceSheet A K) p.paid.1 ⟨u,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩
    (fun ⦃_⦄ y => (a.high y).trans_lt (h.trans_lt (s.gap o p.paid.1 t)))
end
end R5Z.Fee.Pieces.Forest.Relative
