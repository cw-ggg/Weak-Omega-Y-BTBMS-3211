import R5ZFeeReplica
/-! §7.1 未触名时，首枚副列第一后裔不会被省略，且所有可用次行名严格在本父以前。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {i j x m f r u v : ℕ} {g h H : Addr} {s : Symbol} {L : List (ℕ × ℕ)}

theorem range_ground (a : RootRange A (mirror f m h) (f+1) v) :
    f+2 < v ↔ A ground (f+1) (f+2) := by
  constructor
  · intro y
    obtain ⟨_,p⟩ := (a.span (f+2)).mpr ⟨by omega,y⟩
    exact Table.lower p (Table.dest (mirror_low a.starts).bit) (ground_le (Table.valid p))
  intro b
  exact ((a.span _).mp ⟨_,b⟩).2

theorem first_silent (k : Issuer A f m h) (t : after A f < limit f m h)
    (p : RootRange A (mirror f m h) (f+1) v) (l : f+2 < v) (w : m ≤ i) (b : A g i (f+2)) : g ≤ ground := by
  have u := p.bound
  have q := (test_two (by omega : f+2 < A.n) m h).mp t
  have s := (q.resolve_left p.starts.not_lt).2
  exact signal_open ((range_ground p).mp l) ((Table.lt k.last.paid.1).trans (Nat.lt_succ_self _)) s w b

theorem first_visible (k : Issuer A f m h) (t : after A f < limit f m h)
    (p : RootRange A (mirror f m h) (f+1) v) (l : f+2 < v) (plus : ℕ → Prop) (stop : ℕ → ℕ) :
    ¬ Omitted A plus stop (f+2) := by
  have z : ∀ i a, ¬ Owner A i (f+2) a := by
    intro i a own
    obtain ⟨d,H,b,y,_⟩ := owner_iff.mp own
    have w := d.2 ⟨_,(range_ground p).mp l⟩
    have m0 := Table.lt k.last.paid.1
    have u := le_antisymm (first_silent k t p l (by omega : m ≤ i) b.paid.1) (ground_le (Table.valid b.paid.1))
    rw [u] at y;exact Nat.lt_irrefl _ y
  rintro ⟨_,⟨i,a,_,_,_,b⟩|⟨i,_,_,_,_,_,b⟩⟩
  · exact z _ _ b
  exact z _ _ b

def bodyNames (A : Table) (m u : ℕ) := (pathOf A m ++ [m]).filter fun i => decide (A secondRow i (u+1))

def bodyTag (A : Table) (m u v : ℕ) := if u+1 < v ∧ A secondRow 2 (u+1) then
  (bodyNames A m u).getLast?.map (fun i => 2*((pathOf A m ++ [m]).idxOf i) +
    if A publicRow 2 (u+1) then 1 else 0) else none

theorem name_drop_last (p : i ∈ pathOf A m) : (pathOf A m ++ [m]).idxOf i = (pathOf A m).idxOf i := by
  generalize pathOf A m = W at p ⊢
  induction W with
  | nil => contradiction
  | cons a W ih =>
    by_cases t : a = i
    · simp [t]
    simp [t,ih ((List.mem_cons.mp p).resolve_left (Ne.symm t))]

theorem body_tag_lt (k : Issuer A f m h) (t : after A f < limit f m h)
    (p : RootRange A (mirror f m h) (f+1) v) (u : bodyTag A m (f+1) v = some i) :
    i < 2 * positionOf A m := by
  rw [bodyTag] at u
  split at u
  next a =>
    obtain ⟨j,w,rfl⟩ := Option.map_eq_some_iff.mp u
    obtain ⟨W,y⟩ := List.getLast?_eq_some_iff.mp w
    have z : j ∈ bodyNames A m (f+1) := by rw [y];simp
    obtain ⟨b,e⟩ := List.mem_filter.mp z
    have l : j < m := lt_of_not_ge fun v => first_lt.not_ge (first_silent k t p a.1 v (of_decide_eq_true e))
    have g := (List.mem_append.mp b).resolve_right (by simp [l.ne])
    rw [name_drop_last g,positionOf]
    have r := List.idxOf_lt_length_iff.mpr g
    split <;> omega
  contradiction
end
end R5Z.Fee.Pieces
