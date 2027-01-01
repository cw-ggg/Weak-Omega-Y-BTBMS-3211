import R5ZChainTower
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Stem
variable {k d e : ℕ} (s : Stem A x k)

def rowSet (x d : ℕ) : Finset Bit := insert (bare x d,x+1)
    ((Finset.range d).image fun e => (limb x d e,x+1))

theorem row_mem : (h,i) ∈ rowSet x d ↔
    (h = bare x d ∨ ∃ e, e < d ∧ h = limb x d e) ∧ i = x+1 := by
  simp only [rowSet,Finset.mem_insert,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨e,l,rfl,rfl⟩)
    · exact ⟨.inl rfl,rfl⟩
    exact ⟨.inr ⟨e,l,rfl⟩,rfl⟩
  rintro ⟨(rfl|⟨e,l,rfl⟩),rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨e,l,rfl,rfl⟩

theorem row_idx (p : (h,i) ∈ rowSet x d) : h = bare x d ∨ ∃ e, e < d ∧ h = limb x d e :=
  (row_mem.mp p).1

theorem row_disjoint {j : ℕ} (l : d ≠ j) : Disjoint (rowSet x d) (rowSet x j) := by
  rw [Finset.disjoint_left];rintro ⟨a,i⟩ p q
  rcases row_idx p with rfl|⟨e,_,rfl⟩ <;> rcases row_idx q with b|⟨t,_,b⟩ <;>
    simp [bare,limb,l] at b

theorem rows_base (x i : ℕ) : Disjoint (baseSet x i)
    ((Finset.range (k+1)).biUnion (rowSet x)) := by
  rw [Finset.disjoint_left];rintro ⟨a,j⟩ p q
  obtain ⟨u,rfl,rfl⟩ := (baseSet_mem a).mp p
  obtain ⟨d,_,b⟩ := Finset.mem_biUnion.mp q
  rcases row_idx b with r|⟨t,_,r⟩ <;> simp [G,bare,limb,Ne.symm u] at r

include s

theorem mem_rows (a : Addr) (i : ℕ) :
    (a,i) ∈ (baseSet x (x+1) ∪ (Finset.range (k+1)).biUnion (rowSet x)) ↔
      i = x+1 ∧ Loc A (x+1) a ∧ a ≤ bare x k := by
  rw [Finset.mem_union,baseSet_mem,Finset.mem_biUnion]
  constructor
  · rintro (⟨u,rfl,rfl⟩|⟨d,y,p⟩)
    · exact ⟨rfl,s.locG u,(s.root.lt (s.link u) k).le⟩
    have z := (bare_mono x).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp y))
    have b : A (bare x d) x (x+1) := Table.lower s.edge (Loc.head _ _ _) z
    rcases row_mem.mp p with ⟨rfl|⟨e,v,rfl⟩,rfl⟩
    · exact ⟨rfl,dest b,z⟩
    exact ⟨rfl,Loc.after b v,(Addr.tip_lt _ _ _).le.trans z⟩
  rintro ⟨rfl,p,t⟩
  rcases p.atCol with b|⟨P,e,rfl,b⟩
  · rcases s.slots b with ⟨rfl,u⟩|⟨d,y,rfl,_⟩
    · exact .inl ⟨u,rfl,rfl⟩
    exact .inr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le y),row_mem.mpr ⟨.inl rfl,rfl⟩⟩
  rcases b with rfl|b
  · exact ((Addr.tip_left .sky (Nat.lt_succ_self x) k e).not_ge t).elim
  rcases s.slots b with ⟨rfl,_⟩|⟨d,y,rfl,_⟩
  · exact (Nat.not_lt_zero e p.valid.2.2).elim
  exact .inr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le y),row_mem.mpr
    ⟨.inr ⟨e,p.valid.2.2,rfl⟩,rfl⟩⟩

theorem row_fee (o : A.Ordered) (w : Law A W n) (l : x+1 < n) (y : d ≤ k) :
    (rowSet x d).sum W = (k+1-d)+d*(k+2-d) := by
  have a : (bare x d,x+1) ∉ ((Finset.range d).image fun e => (limb x d e,x+1)) := by
    simp [limb,bare]
  have b : ∀ e ∈ Finset.range d, W (limb x d e,x+1) = k+2-d := by
    intro e r;cases d with
    | zero => simp at r
    | succ d => have := s.branchWeight o w l y e;omega
  rw [rowSet,Finset.sum_insert a,Finset.sum_image (by
    intro i _ j _ eq;simp [limb] at eq;exact eq),Finset.sum_congr rfl b,
    Finset.sum_const,Finset.card_range,smul_eq_mul]
  have := s.weight o w l y;omega
end Stem
end
end R5ZChain
