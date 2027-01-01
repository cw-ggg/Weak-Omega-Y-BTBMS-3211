import R5ZFeeTwoRows
/-! 有效次较低时，首低孩子的本父实行与主点相同，最低一行单独除去。 -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {H h g b : Addr} {x i q d j v m r n : ℕ} {α : Type} [LinearOrder α] [OrderBot α]

def insideRows (A : Table) (x : ℕ) (b g : Addr) := (rows A x).filter fun a => decide (b < a.1 ∧ a.1 < g)

theorem inside_iff {a : Row} : a ∈ insideRows A x b g ↔ Pays (col A x) a.1 a.2 ∧ b < a.1 ∧ a.1 < g := by
  rw [insideRows,List.mem_filter,mem_rows,decide_eq_true_eq]

def insideBill (M : Sheet α) (A : Table) (x : ℕ) (b g : Addr) :=
  account (posted M A x) mark (insideRows A x b g)

namespace Pieces.Issuer
variable (p : Pieces.Issuer A x m H) (l : SlotMax A (x+1) x ground)
include p l

theorem restored (k : m ≤ i) (u : i < x) (y : A h i (x+1)) : A h i x := by
  by_contra n
  obtain ⟨j,b,t,_,e,_⟩ := Table.order l.bit u y n
  exact (k.trans_lt t).not_ge (p.direct.2 ⟨_,e⟩)

theorem before_payer (u : ground < h) (v : A h i (x+1)) : i ≤ m := by
  rcases (Nat.lt_succ_iff.mp (Table.lt v)).lt_or_eq with t|rfl
  · exact le_of_not_gt fun k => k.not_ge (p.direct.2 ⟨_,p.restored l k.le t v⟩)
  exact (u.not_ge (l.high v)).elim

theorem lower_bits (y : A g m (x+1)) (u : ground < h) (v : h ≤ g) :
    Pays (col A (x+1)) h i ↔ Pays (col A x) h i := by
  have paid : Pays (col A (x+1)) g m := ⟨y,fun ⦃_⦄ a => p.before_payer l (u.trans_le v) a⟩
  constructor
  · intro k
    have e := le_antisymm (p.before_payer l u k.1) (payer_antitone (A.fits _) k paid v)
    subst i
    exact ⟨p.restored l le_rfl p.direct.1.left k.1,fun ⦃_⦄ b => p.direct.2 ⟨_,b⟩⟩
  intro k
  obtain rfl := p.own k
  exact ⟨Table.lower y (Table.loc k.1) v,fun ⦃_⦄ b => p.before_payer l u b⟩

theorem lower_rows (y : A g m (x+1)) (z : ground ≤ b) : insideRows A (x+1) b g = insideRows A x b g := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply List.Pairwise.eq_of_mem_iff (r:=Asc)
    ((rows_asc A (x+1)).filter _) ((rows_asc A x).filter _)
  intro a
  change a ∈ insideRows A (x+1) b g ↔ a ∈ insideRows A x b g
  rw [inside_iff,inside_iff]
  exact and_congr_left fun t => p.lower_bits l y (z.trans_lt t.1) t.2.le

theorem lower_charges (M : Sheet α) (y : A g m (x+1)) (z : ground ≤ b) :
    insideBill M A (x+1) b g = insideBill M A x b g := by
  have a := p.restored l le_rfl p.direct.1.left y
  rw [insideBill,insideBill,p.lower_rows l y z,account,account]
  congr 1
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v s
  obtain ⟨u,_,e⟩ := inside_iff.mp s
  have n : ¬ LastPaid A (x+1) v.2 v.1 := fun w => e.not_ge (w.high y)
  have n' : ¬ LastPaid A x v.2 v.1 := fun w => e.not_ge (w.high a)
  rw [posted,if_neg n,posted,if_neg n',Sheet.nominal,Sheet.nominal,
    M.old_eq ((Table.le u.1).trans_lt (Table.lt u.1)) (.inr ⟨_,l.bit⟩)]
end Pieces.Issuer
end
end R5Z.Fee
