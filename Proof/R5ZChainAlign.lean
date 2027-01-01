import R5ZChainExtend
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
variable {d k : ℕ} {F : Weight}

theorem align (u : Anchor A 4) (a : A G 0 4) (b : col A x = clip A 4 (hi k) (hi k)) :
    col A x = col (T k) 5 := by
  rw [b,(fifth k).form]
  have t : ∀ g i, A g i 4 ↔ T k g i 4 := by
    intro g i;constructor
    · intro y;obtain ⟨rfl,rfl⟩ := u y;exact (base k).bit
    intro y;obtain ⟨rfl,rfl⟩ := mid k y;exact a
  have l (g : Addr) : Loc A 4 g ↔ Loc (T k) 4 g := by
    constructor <;> rintro ⟨v,p|⟨h,j,rfl,e⟩⟩
    · exact ⟨v,.inl ((t _ _).mp p)⟩
    · exact ⟨v,.inr ⟨_,_,rfl,e.imp_right (t _ _).mp⟩⟩
    · exact ⟨v,.inl ((t _ _).mpr p)⟩
    exact ⟨v,.inr ⟨_,_,rfl,e.imp_right (t _ _).mpr⟩⟩
  apply column_eq;intro g i;simp only [clip,t,l]

theorem neutral (u : Anchor A 4) (w : Law A W n) (l : 4 < n)
    (v : T k h i 5) : W (h,i) = 1 := by
  change col (T k) _ _ _ at v;rw [(fifth k).form] at v
  rcases v with ⟨p,_⟩|⟨rfl,p,_⟩
  · obtain ⟨rfl,rfl⟩ := mid k p;exact (zero_anchor _).Gweight w (by omega)
  rcases (mid k).local_cases p with ⟨_,rfl⟩|⟨r,rfl⟩
  · exact u.Gweight w l
  exact u.weight w l _

theorem weight_move (u : Anchor A 4) (b : col A x = col (T k) 5) (w : Law A W n)
    (z : Law (T k) F 9) (l : x < n) (a : 5 ≤ x) (h : Addr) :
    W (h.map (push 5 (x-5)),x) = F (h,5) := by
  have e : (pieces (col (T k) 5)).filter (fun p => h.map (push 5 (x-5)) < p.1) =
      (pieces (col (T k) 5)).filter (fun p => h < p.1) := by
    ext ⟨g,i⟩;rw [Finset.mem_filter,Finset.mem_filter,pieces_iff ((T k).fits _)]
    apply and_congr_right;intro p
    have y := map_left (d:=x-5) (Table.valid p) ((Table.size p).trans (Table.lt p))
    exact (show _ ↔ h < g by rw [← (shiftMono 5 (x-5)).lt_iff_lt (a:=h) (b:=g),y])
  rw [w l,z (by decide : 5 < 9),b,e];congr 1;apply Finset.sum_congr rfl
  rintro ⟨g,i⟩ p
  have y := (pieces_iff ((T k).fits _)).mp (Finset.mem_filter.mp p).1
  exact (neutral u w (by omega) y).trans (neutral (mid k) z (by decide) y).symm
end Leaf
end
end R5ZChain
