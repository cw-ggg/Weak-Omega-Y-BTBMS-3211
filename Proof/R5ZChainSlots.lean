import R5ZChainAlign
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Leaf
open OneY.Normalization (push)
variable {d k : ℕ}

theorem moved_slots (b : col A x = col (T k) 5) (a : 5 ≤ x) :
    let t := (pieces (col (T k) 6)).filter (fun p => p.2 = 5)
    let f := fun p : Bit => (p.1.map (push 5 (x-5)),x)
    ∀ g i, (g,i) ∈ t.image f ↔ i = x ∧ Loc A x g ∧ g ≤ hi k := by
  have m : (hi k).map (push 5 (x-5)) = hi k := rfl
  have orig {g i} (v : T k g i 5) : g.map (push 5 (x-5)) = g := by
    exact map_left (Table.valid v) ((Table.size v).trans (Table.lt v))
  have q (g : Addr) : A g g.q x ↔ T k g g.q 5 := by change col A _ _ _ ↔ _;rw [b];rfl
  intro t f g i;rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨h,j⟩,p,eq⟩
    obtain ⟨ha,xb⟩ := Prod.mk.inj (show (h.map (push 5 (x-5)),x) = (g,i) from eq)
    subst g i
    obtain ⟨v,e⟩ := Finset.mem_filter.mp p
    change j = 5 at e;subst j
    have y := (pieces_iff ((T k).fits 6)).mp v
    rw [sixth,clip_at] at y
    change x = x ∧ Loc A x (h.map _) ∧ h.map _ ≤ _
    refine ⟨rfl,?_,((shiftMono 5 (x-5)).monotone y.2).trans_eq m⟩
    rcases y.1.atCol with w|⟨P,r,rfl,e⟩
    · rw [orig w];exact Loc.of_bit ((q _).mpr w)
    rw [Addr.map_tip,push_at,Nat.add_sub_of_le a]
    rcases e with rfl|z
    · exact Loc.head _ _ _
    rw [orig z];exact Loc.after ((q _).mpr z) y.1.valid.2.2
  rintro ⟨e,p,z⟩;subst i
  obtain ⟨h,l,rfl⟩ : ∃ h, Loc (T k) 5 h ∧ h.map (push 5 (x-5)) = g := by
    rcases p.atCol with w|⟨P,r,rfl,e⟩
    · exact ⟨_,Loc.of_bit ((q _).mp w),orig ((q _).mp w)⟩
    rcases e with rfl|y
    · exact ⟨_,Loc.head 5 r _,by rw [Addr.map_tip,push_at,Nat.add_sub_of_le a];rfl⟩
    have u := (q _).mp y
    exact ⟨_,Loc.after u p.valid.2.2,by rw [Addr.map_tip,push_at,Nat.add_sub_of_le a,orig u]⟩
  refine ⟨(h,5),Finset.mem_filter.mpr ⟨(pieces_iff ((T k).fits _)).mpr ?_,rfl⟩,rfl⟩
  change col (T k) 6 h 5;rw [sixth,clip_at]
  exact ⟨l,(shiftMono 5 (x-5)).le_iff_le.mp (z.trans_eq m.symm)⟩
end Leaf
end
end R5ZChain
