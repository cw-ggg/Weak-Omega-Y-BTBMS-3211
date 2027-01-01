import R5ZFeeEnd
/-! 从各列原始收费取得转交链所需的全部预支性质和末款形状。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table
open Failure
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m q j d : ℕ} {R : Receipts α} {P : List (Letter α)} {D : List (Slot α)}

def Miss (A : Table) (r : ℕ) (H : Addr) := ∀ ⦃g⦄, A g r (r+1) → g < H.tip r 0

/-- 本次结账的两份原料是自身末高以前的真行和紧后孩子的首个实父段。
    首孩子不进公用收费的情形允许记空，但须在本组低位之前。 -/
structure Reading (R : Receipts α) (A : Table) (r : ℕ) (H : Addr) : Prop where
  own : (R.atRow r H).prior = reduce (before R.toSheet A r H)
  child : (Miss A r H ∧ (R.atRow r H).incoming = []) ∨
    ∃ g P, SlotMax A (r+1) r g ∧ Tender R A r g P (R.atRow r H).later ∧
      (R.atRow r H).incoming = reduce P

namespace Reading
variable (v : Reading R A r H) (p : LastPaid A r m H) (t : 0 < H.deg) (a : R.Siblings A)
include v

theorem at_band (b : Band A H r g) :
    ∃ P, Tender R A r g P (R.atRow r H).later ∧ (R.atRow r H).incoming = reduce P := by
  rcases v.child with ⟨w,_⟩|⟨h,P,s,z,e⟩
  · exact ((w b.max.bit).not_ge b.reach).elim
  obtain rfl := le_antisymm (s.high b.max.bit) (b.max.high s.bit)
  exact ⟨_,z,e⟩

include p a in
theorem below (l : Miss A r H) : (R.atRow r H).incoming ≤ (R.atRow r H).prior := by
  rw [v.own]
  rcases v.child with ⟨_,k⟩|⟨g,P,s,z,e⟩
  · rw [k];exact nilLe _
  rw [e]
  exact (z.upper s a).trans (below_bound _ p.paid.1
    ⟨⟨_,s.bit⟩,fun ⦃_⦄ b => Nat.lt_succ_iff.mp b.left⟩ l)

include p t

theorem above (e : H < h) (y : A h r (r+1)) :
    credit (R.atRow r H).prior [pureFee H.deg] < (R.atRow r H).incoming := by
  rw [v.own]
  rcases v.child with ⟨w,_⟩|⟨g,P,s,z,b⟩
  · exact ((w y).not_ge ((Addr.tip_lt _ _ _).trans e).le).elim
  rw [b];exact z.over s p (e.trans_le (s.high y)) t

include a

theorem valid : (R.atRow r H).valid (R.name r) H.deg := by
  by_cases l : Miss A r H
  · have e := v.below p a l
    refine ⟨?_,fun h => (h.not_ge e).elim,fun h => ((credit_pos _ _).not_ge (h.symm.trans_le e)).elim⟩
    rcases v.child with ⟨_,k⟩|⟨_,_,_,_,k⟩
    · rw [k];exact .nil
    rw [k];exact reduce_desc _
  obtain ⟨g,P,s,z,b⟩ := v.child.resolve_left (fun f => l f.1)
  rcases lt_or_ge H g with h|h
  · have x := v.above p t h s.bit
    refine ⟨?_,fun _ y => (x.not_ge y).elim,fun k => (x.ne' k).elim⟩
    rw [b];exact reduce_desc _
  have y : Band A H r g := h.eq_or_lt.elim (fun e => by subst g;exact .top s)
    (fun e => .mid s (le_of_not_gt (fun y => l fun ⦃_⦄ f => (s.high f).trans_lt y)) e)
  rw [Advance.valid,v.own,b];exact z.shape p y t

theorem register : R.Register A r H := by
  refine ⟨v.valid p t a,v.below p a,fun ⦃_⦄ u y => (v.above p t u y).le,?_,?_,?_,?_⟩
  · intro g b e z
    obtain ⟨P,w,s⟩ := v.at_band b
    rw [s,v.own];exact w.paid_zero p b t e z
  · intro g b e z u
    obtain ⟨P,w,s⟩ := v.at_band b
    rw [s,v.own];exact w.paid_part p b e z u
  · intro g b e z u
    obtain ⟨P,w,s⟩ := v.at_band b
    dsimp only
    rw [s,v.own];exact w.paid_full p b e z u
  intro g X b h y n
  obtain ⟨P,w,s⟩ := v.at_band b
  rw [s,v.own];exact w.turned p b t h y n
end Reading

/-- 只向当前可能转交的正次末高索取原单。 -/
def ReadAt (R : Receipts α) (A : Table) (q d j : ℕ) :=
  ∀ ⦃r m H⦄, q ≤ r → r ≤ j+d → m < q → LastPaid A r m H → 0 < H.deg → Reading R A r H

theorem mint (o : A.Ordered) (a : R.Accepted A) (s : Twins R.toSheet A) (v : ReadAt R A q d j)
    (t : ∀ i, ⊥ < R.packet i) : Accounts R A q d j := by
  have w := twin_siblings o a s
  refine ⟨a,w,t,fun ⦃_ _ _⦄ l u k b e => (v l.le u k b e).valid b e w,?_⟩
  intro r m H p e
  have k := p.fromQ
  have l := p.before
  exact ⟨(v k (by omega) p.old p.left e).register p.left e w,
    (v (by omega) (by omega) p.old p.right e).register p.right e w⟩
end
end R5Z.Fee
