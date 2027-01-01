import R5ZChainSlots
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

def slots (k : ℕ) := (pieces (col (T k) 6)).filter (fun p => p.2 = 5)

theorem reference (w : Law (T k) W 9) : (slots k).sum W = H k := by
  have q (a : Addr) (i : ℕ) : (a,i) ∈ slots k ↔ i = 5 ∧ Loc (T k) 5 a ∧ a ≤ hi k := by
    rw [slots,Finset.mem_filter,pieces_iff ((T k).fits _),and_comm];apply and_congr_right
    intro t;change i = 5 at t;subst i;rw [sixth,clip_at]
  have a := actual_fee (s:=Z k) (v:=k+5) (by decide : 0 < 5) (by change 5 < 9;decide) rfl w (by decide)
  have b := actual_fee (s:=Z k) (v:=k+5+H k) (by decide : 0 < 6) (by change 6 < 9;decide) rfl w (by decide)
  change fee W (col (T k) 6) + 1 = _ at b
  rw [sixth,clip_fee (code_order _) (dest (fifth k).edge) le_rfl _ q,
    floor_all (fun ⦃_ _⦄ p => (fifth k).bound p)] at b
  rw [show 4+1 = (5:ℕ) from rfl] at b;unfold T at *;omega

theorem payment (u : Anchor A 4) (b : col A x = col (T k) 5) (w : Law A W n)
    (l : x < n) (a : 5 ≤ x) (o : A.Ordered) (d : ℕ) :
    fee W (clip A x (bare x d) (bare x d)) = fee W (col A x) + (H k + (d+1)) := by
  obtain ⟨F,z⟩ := supply (T k) 9
  let f := fun p : Bit => (p.1.map (push 5 (x-5)),x)
  have t : ((slots k).image f).sum W = H k := by
    rw [Finset.sum_image,← reference z]
    · apply Finset.sum_congr rfl
      rintro ⟨h,i⟩ v
      have e : i = 5 := (Finset.mem_filter.mp v).2
      subst i;exact weight_move u b w z l a h
    rintro ⟨h,i⟩ q ⟨g,j⟩ r y
    exact Prod.ext ((shiftMono _ _).injective (congrArg Prod.fst y))
      ((show i = 5 from (Finset.mem_filter.mp q).2).trans (show j = 5 from (Finset.mem_filter.mp r).2).symm)
  have y : hi k < bare x d := Addr.tip_left _ (by omega : 4 < x) _ _
  have c : ∀ ⦃g i⦄, A g i x → g ≤ hi k := by
    intro g i p;change col A x _ _ at p;rw [b] at p;exact (fifth k).bound p
  have r : ∀ g i, (g,i) ∈ ((slots k).image f ∪ stems x d) ↔ i = x ∧ Loc A x g ∧ g ≤ bare x d := by
    intro g i;unfold f;rw [Finset.mem_union,stem_mem,slots,moved_slots b a]
    constructor
    · rintro (⟨rfl,h,m⟩|⟨j,m,rfl,rfl⟩)
      · exact ⟨rfl,h,m.trans y.le⟩
      exact ⟨rfl,Loc.head _ _ _,(bare_mono _).monotone m⟩
    rintro ⟨e,p,v⟩
    rcases p.atCol with h|⟨P,j,rfl,q⟩
    · exact .inl ⟨e,p,c h⟩
    rcases q with rfl|h
    · exact .inr ⟨_,(bare_mono _).le_iff_le.mp v,rfl,e⟩
    exact .inl ⟨e,p,(Addr.tip_lt _ _ _).le.trans (c h)⟩
  have e : Disjoint ((slots k).image f) (stems x d) := by
    rw [Finset.disjoint_left];rintro ⟨g,i⟩ p q
    obtain ⟨j,_,rfl,_⟩ := stem_mem.mp q
    exact (Addr.tip_left _ (by omega : 4 < x) _ _).not_ge (((moved_slots b a _ _).mp p).2.2)
  have e' (j : ℕ) : W (bare x j,x) = 1 := by
    have z := split_fee w l (bare x j)
    rw [floor_all (h:=bare x j) (fun ⦃_ _⦄ p => (c p).trans (Addr.tip_left _ (by omega : 4 < x) _ _).le)] at z;omega
  rw [clip_fee o (show Loc A x (bare x d) from Loc.head _ _ _) le_rfl _ r,floor_all (fun ⦃_ _⦄ p => (c p).trans y.le),
    Finset.sum_union e,t,stems,Finset.sum_image (fun _ _ _ _ h => (bare_mono _).injective (congrArg Prod.fst h))]
  simp [e']
end Leaf
end
end R5ZChain
