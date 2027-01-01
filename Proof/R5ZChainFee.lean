import R5ZChainClip
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

def floorFee (A : Table) (W : Weight) (x : ℕ) (h : Addr) :=
  ∑ p ∈ pieces (col A x) with p.1 ≤ h, W p

theorem split_fee (w : Law A W n) (l : x < n) (h : Addr) :
    floorFee A W x h + W (h,x) = fee W (col A x) + 1 := by
  rw [w l, Nat.add_comm 1,← Nat.add_assoc]
  unfold floorFee fee
  rw [← Finset.sum_filter_add_sum_filter_not (pieces (col A x)) (fun p => p.1 ≤ h) W]
  simp only [not_le]

theorem clip_fee (o : A.Ordered) (z : Loc A x g) (v : g ≤ h) (s : Finset Bit)
    (e : ∀ a i, (a,i) ∈ s ↔ i = x ∧ Loc A x a ∧ a ≤ g) :
    fee W (clip A x h g) = floorFee A W x h + s.sum W := by
  let t := (pieces (col A x)).filter fun p => p.1 ≤ h
  have k : pieces (clip A x h g) = t ∪ s := by
    ext ⟨a,i⟩;rw [pieces_iff (clip_ready o z v).1,Finset.mem_union,Finset.mem_filter,
      pieces_iff (A.fits _),e];rfl
  have r : Disjoint t s := by
    rw [Finset.disjoint_left]
    rintro ⟨a,i⟩ p b
    have l : i < x := Table.lt ((pieces_iff (A.fits _)).mp (Finset.mem_filter.mp p).1)
    exact l.ne ((e a i).mp b).1
  rw [fee,k,Finset.sum_union r];rfl

theorem clip_G (o : A.Ordered) (z : Loc A x G) (v : G ≤ h) :
    fee W (clip A x h G) = floorFee A W x h + W (G,x) := by
  rw [clip_fee o z v {(G,x)},Finset.sum_singleton]
  intro a i;rw [Finset.mem_singleton,Prod.mk.injEq]
  exact ⟨fun ⟨e,t⟩ => ⟨t,e.symm ▸ z,e.le⟩,fun ⟨t,b,l⟩ => ⟨le_antisymm l (Gmin b),t⟩⟩

theorem floor_exact (s : Finset Bit) (e : ∀ a i, (a,i) ∈ s ↔ A a i x ∧ a ≤ h) :
    floorFee A W x h = s.sum W := by
  have k : (pieces (col A x)).filter (fun p => p.1 ≤ h) = s := by
    ext ⟨a,i⟩;rw [Finset.mem_filter,pieces_iff (A.fits _),e];rfl
  rw [floorFee,k]

theorem floor_all (u : ∀ ⦃a i⦄, A a i x → a ≤ h) : floorFee A W x h = fee W (col A x) := by
  unfold floorFee fee;rw [Finset.filter_true_of_mem]
  exact fun p b => u ((pieces_iff (A.fits _)).mp b)

theorem floor_clip (o : A.Ordered) (a : Loc A x h)
    (r : h ≤ g) (k : col A (x+1) = clip A x g g) :
    floorFee A W (x+1) h = fee W (clip A x h h) := by
  unfold floorFee fee;congr 1
  ext ⟨t,i⟩;rw [Finset.mem_filter,pieces_iff (A.fits _),pieces_iff (clip_ready o a le_rfl).1,k]
  simp only [clip];constructor
  · rintro ⟨(⟨p,_⟩|⟨e,b,_⟩),l⟩
    · exact .inl ⟨p,l⟩
    exact .inr ⟨e,b,l⟩
  rintro (⟨p,l⟩|⟨e,b,l⟩)
  · exact ⟨.inl ⟨p,l.trans r⟩,l⟩
  exact ⟨.inr ⟨e,b,l.trans r⟩,l⟩
end
end R5ZChain
