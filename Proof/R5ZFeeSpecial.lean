import R5ZFeePaidMove
/-! §7.3 将主发出点自己的公开列和普通结余的递推分开。同父段保留原地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A B : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}

def principal (A : Table) (x : ℕ) := if k : ∃ p : ℕ × Addr, Pieces.Issuer A x p.1 p.2 then
  some k.choose else none

theorem principal_iff : principal A x = some (m,h) ↔ Pieces.Issuer A x m h := by
  unfold principal
  split
  next w =>
    have k := w.choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => by rw [e] at k;exact k,fun v => Prod.ext (k.last.unique v.last).1 (k.last.unique v.last).2⟩
  next w => exact ⟨fun e => by contradiction,fun t => (w ⟨(m,h),t⟩).elim⟩

theorem owner_low (v : A h m x) (t : 0 < h.deg) :
    A (low h m) m x ∧ low h m < h ∧ (low h m).q = m ∧ (low h m).deg = 0 := by
  rcases (Table.loc v).atCol with w|⟨P,d,rfl,_⟩
  · rw [low.eq_def,if_pos (Table.lt w)]
    have l := Addr.tip_lt h m 0
    exact ⟨Table.lower v (Loc.after w ((Addr.permits_iff (Table.pos w)).mpr t)) l.le,l,rfl,rfl⟩
  rw [low.eq_def,Addr.q_tip,if_neg (lt_irrefl _)]
  have l := Addr.tip_right P m (show 0 < d from t)
  refine ⟨Table.lower v ?_ l.le,l,rfl,rfl⟩
  rcases (Table.loc v).prefix with rfl|w
  · exact Loc.head _ _ _
  exact Loc.after w ((Addr.permits_iff (Table.pos w)).mpr
    (Nat.zero_lt_of_lt ((Addr.permits_iff (Table.pos w)).mp (Table.valid v).2.2)))

/-- 从真正低孩子转父或在本组较低的正次终止。 -/
def Lowered (A : Table) (x m : ℕ) (h : Addr) := SlotMax A (x+1) x ground ∧
  ∃ g, SlotMax A (x+1) m g ∧ low g m = low h m ∧ 0 < g.deg ∧ g.deg < h.deg

def CollectLow (A : Table) (x m j : ℕ) (l : Addr) :=
  Direct A x j ∧ SlotMax A j x ground ∧ SlotMax A j m l

def rangeRows (b l : Addr) (a : Row) := decide (b < a.1 ∧ a.1 ≤ l)

def privateBill (R : Receipts α) (A : Table) (x : ℕ) (b l : Addr) :=
  account (posted R.toSheet A x) mark ((rows A x).filter (rangeRows b l))

/-- 未满主点只向原父收至组底的实付前缀，后接私段以后的真转交。 -/
def privatePay (R : Receipts α) (A : Table) (x m j : ℕ) (b l : Addr) :=
  credit (privateBill R A x b l) (if CollectLow A x m j l then laterCharge R A j (l < ·) else [])

def published (R : Receipts α) (A : Table) (stop : ℕ → ℕ) (b : Addr) (x : ℕ) :=
  match principal A x with
  | none => laterCharge R A x (b < ·)
  | some (m,h) =>
    if R.plus x then
      if Lowered A x m h then laterCharge R A (x+1) (b < ·) else laterCharge R A x (b < ·)
    else privatePay R A x m (stop x) b (low h m)

theorem low_plain (v : Direct A x j) (t : SlotMax A j x ground) : principal A j = none := by
  cases e : principal A j with
  | none => rfl
  | some p =>
    obtain ⟨m,h⟩ := p
    have k := principal_iff.mp e
    obtain rfl := le_antisymm (v.2 k.direct.1) (k.direct.2 v.1)
    have eq := le_antisymm (t.high k.last.paid.1) (ground_le (Table.valid k.last.paid.1))
    have z := k.positive
    rw [eq] at z;exact (Nat.lt_irrefl 0 z).elim

theorem lower_plain (e : Lowered A x m h) : principal A (x+1) = none :=
  low_plain ⟨⟨_,e.1.bit⟩,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩ e.1

theorem lower_paid (k : Pieces.Issuer A x m h) (p : R.plus x) (e : Lowered A x m h)
    (stop : ℕ → ℕ) (b : Addr) : published R A stop b x = published R A stop b (x+1) := by
  rw [published,principal_iff.mpr k,published,lower_plain e];simp only [p,if_true,e]

theorem private_tail (k : Pieces.Issuer A x m h) (p : ¬ R.plus x)
    (w : CollectLow A x m (stop x) (low h m)) (b : Addr) :
    published R A stop b x = credit (privateBill R A x b (low h m))
      (published R A stop (low h m) (stop x)) := by
  rw [published,principal_iff.mpr k,published,low_plain w.1 w.2.1];simp only [p,if_false,privatePay,w,if_true]
end
end R5Z.Fee
