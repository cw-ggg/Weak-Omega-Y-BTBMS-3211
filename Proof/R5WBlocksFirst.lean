import R5WBlocksSplit

/-! The first difference either enters a later root, terminates the
smaller block or compares two nonempty columns in the same block. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Geo Second Classical R5KProgram
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} {D : Decoder m} {T : BitTest (good m)}

def SliceLT (D : Decoder m) (x y j : N) := ∃ r, Inside R y j r ∧
  (∀ i < r, (Inside R x j i ↔ Inside R y j i) ∧ get R x i = get R y i) ∧
  ((∀ i, Inside R x j i → i < r) ∨
    Inside R x j r ∧ First R (EntryLT R D) (get R x r) (get R y r))

theorem complete {x y r j : N} (p : Agree R x y r) (sx : r ≤ len R x) (sy : r ≤ len R y)
    (l : ∀ i, Inside R x j i → i < r) (k : ∀ i, Inside R y j i → i < r) :
    EqualSlice R x y j := by
  exact ⟨fun i => ⟨fun a => (shared R p sx sy j i (l i a)).mp a,
    fun a => (shared R p sx sy j i (k i a)).mpr a⟩,fun i a => p i (l i a)⟩

theorem first_from_root {x y : N} (py : R.zero < len R y → roots.sees R y R.zero) (lt : WordLT R D x y) :
    ∃ j, j < total R y ∧
      (∀ k < j, k < total R y ∧ k < total R x ∧ EqualSlice R x y k) ∧
      (j < total R x → SliceLT R D x y j) := by
  obtain ⟨r,sy,p,d⟩ := lt
  have sx : r ≤ len R x := d.elim Eq.le fun a => a.1.le
  have count := counts_agree R p r le_rfl
  obtain ⟨j,a,_⟩ := exists_block_from_root R py sy
  have jy := in_range R a
  have atY : ¬roots.sees R y r → roots.count R y r = R.S j := by
    intro h
    have e := a.2
    rwa [tag,roots.step R,if_neg h] at e
  have lower : j ≤ roots.count R y r := by
    by_cases hit : roots.sees R y r
    · have e := a.2
      rw [tag,roots.step R,if_pos hit] at e
      exact (R.succ_injective e).symm.le
    rw [atY hit]
    exact ((lt_next R).mpr le_rfl).le
  have body (h : r < len R x) : ¬roots.sees R y r := by
    intro hit
    obtain ⟨_,i,hi,_⟩ := d.resolve_left h.ne
    rw [(sees_iff R _ _).mp hit] at hi
    exact (zero_le R _).not_gt hi
  have ends (h : r < len R x) : R.S j ≤ tag R x r := by
    rw [← atY (body h),← count]
    exact roots.mono R x ((lt_next R).mpr le_rfl).le
  refine ⟨j,jy,?_,?_⟩
  · intro k kl
    have ky := kl.trans jy
    have kx : k < total R x := (kl.trans_le (lower.trans_eq count.symm)).trans_le
      (roots.mono R x sx)
    have l := (next R).mpr kl
    have s := (lt_next R).mpr l
    refine ⟨ky,kx,complete R p sx sy.le ?_ (fun _ t => past R t (s.trans_eq a.2.symm))⟩
    intro i t
    rcases sx.eq_or_lt with e|h
    · exact t.1.trans_eq e.symm
    exact past R t (s.trans_le (ends h))
  intro jx
  refine ⟨r,a,fun i l => ⟨shared R p sx sy.le j i l,p i l⟩,?_⟩
  rcases d with e|⟨h,q⟩
  · exact .inl fun _ t => t.1.trans_eq e.symm
  rcases (ends h).eq_or_lt with e|l
  · exact .inr ⟨⟨h,e.symm⟩,q⟩
  exact .inl fun _ t => past R t l

theorem first {x y : N} (py : Physical R m y) (lt : WordLT R D x y) :
    ∃ j, j < total R y ∧
      (∀ k < j, k < total R y ∧ k < total R x ∧ EqualSlice R x y k) ∧
      (j < total R x → SliceLT R D x y j) :=
  first_from_root R (origin R py) lt

theorem first_marked (c : Certified D T) {x y : N} (hx : Marked R D x) (hy : Marked R D y)
    (e : Earlier R x y) : ∃ j, j < total R y ∧
      (∀ k < j, k < total R y ∧ k < total R x ∧ EqualSlice R x y k) ∧
      (j < total R x → SliceLT R D x y j) := by
  have ax := (c R x hx.1).1
  have ay := (c R y hy.1).1
  have t := (core_pair R D ax ay).mpr e
  apply first R hy.2.1
  rcases le_total x y with l|l
  · exact ((ay x l).2 y le_rfl).mp t
  exact ((ax x le_rfl).2 y l).mp t

end
end R5WBlocks
