import R5WRebaseLaws

/-! A local reading of each comparison suffices. Pointwise equality of letters
is derived in the linear order, without assuming ordered child rows. -/
set_option autoImplicit false
namespace R5WRebase
open R5WBlocks R5WCode R5WInternal R5WBranches OneY.PairPTO.ACA
noncomputable section
variable {N X J K : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} {D : Decoder m} {d : N → N} [LinearOrder J] [LinearOrder K]
  {z : X → N} {ok : X → Prop} {L : X → N → J} {Z : X → K} {r s : X} {i j : N}

structure Reads (D : Decoder m) (z : X → N) (ok : X → Prop) (L : X → N → J) (Z : X → K) : Prop where
  single : ∀ r, ok r → ∀ i j, i < count R (z r) → j < count R (z r) →
    ∃ f B, Cap R (z r) f B ∧ Increasing R (z r) f ∧
      (Less R D (z r) f i (z r) f j B ↔ L r i < L r j)
  pair : ∀ s r, ok s → ok r → ∃ f g B, Cap R (z s) f B ∧ Cap R (z r) g B ∧
    (Z s < Z r → BodyLT R D (z s) f (z r) g B) ∧
    ∀ j, j < count R (z s) → j < count R (z r) →
      (Less R D (z s) f j (z r) g j B ↔ L s j < L r j) ∧
      (Less R D (z r) g j (z s) f j B ↔ L r j < L s j)

theorem Reads.weak (w : Reads R D z ok L Z) (law : Laws R D d)
    (real : ∀ x, ok x → Covered R d (z x)) (a : ok r) (ij : i ≤ j) (hj : j < count R (z r)) :
    L r j ≤ L r i := by
  obtain ⟨f,B,c,t,e⟩ := w.single r a i j (ij.trans_lt hj) hj
  exact le_of_not_gt (mt e.mpr (law.weak _ f B (real r a) c t j hj _ ((lt_next R).mpr ij)))

theorem Reads.firstDiff (w : Reads R D z ok L Z) (law : Laws R D d)
    (real : ∀ x, ok x → Covered R d (z x)) (a : ok r) (b : ok s) (l : Z s < Z r) :
    ∃ i, i < count R (z r) ∧ (∀ j, j < i → j < count R (z r) ∧ j < count R (z s) ∧ L r j = L s j) ∧
      (i < count R (z s) → L s i < L r i) := by
  obtain ⟨f,g,B,c,h,u,e⟩ := w.pair s r b a
  obtain ⟨i,hi,pre,lt⟩ := law.split _ f _ g B (real s b) (real r a) c h (u l)
  refine ⟨i,hi,?_,fun t => (e i t hi).1.mp (lt t)⟩
  intro j hj
  obtain ⟨t,k,p⟩ := pre j hj
  obtain ⟨x,y⟩ := e j t (hj.trans hi)
  exact ⟨hj.trans hi,t,le_antisymm (not_lt.mp (mt x.mpr k)) (not_lt.mp (mt y.mpr p))⟩
end
end R5WRebase
