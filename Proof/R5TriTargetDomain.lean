import R5TriTargetRank

/-! Invariants of the frames that can occur in the five-leaf calculation. -/
set_option autoImplicit false
namespace R5TriTarget
open YNext.TreeBook
open OmegaY (Row)
open YNext.TreeBook.Table.Ledger
variable {K i x d n : ℕ} {A B H : Frame} {s : Row}

structure Zone (K : ℕ) (A : Frame) : Prop where
  width : 23 ≤ A.width
  limit : A.limit = base K 5
  sound : YNext.TreeBook.Sound A K

theorem Zone.start (K : ℕ) : Zone K (initial K 0) :=
  ⟨le_rfl,rfl,begin_sound K 3 23⟩

theorem Zone.step (z : Zone K A) (w : A.width ≤ B.width) (l : B.limit = A.limit)
    (h : YNext.TreeBook.Sound B K) : Zone K B := ⟨z.width.trans w,l.trans z.limit,h⟩

theorem Zone.degree (z : Zone K A) (h : Row.bump s d = A.limit) : d = K :=
  OmegaY.PTO.bump_degree (b := base K 4) (h.trans z.limit)

/-- Every original band is still represented, even after horizontal insertions. -/
theorem Zone.band (z : Zone K A) (w : x < A.width) (l : i < 5) : In A x (base K i) := by
  induction i with
  | zero => exact z.sound.first w
  | succ i ih =>
    by_contra h
    have b := z.sound.complete w (ih (by omega))
      (show Row.bump (base K i) K < A.limit from (base_increasing K l).trans_eq z.limit.symm) h
    obtain ⟨_,p,_⟩ := b
    exact (lt_irrefl K) p.height

theorem Zone.cap (k : 0 < K) (z : Zone K A) (w : x < A.width) (h : In A x s) : s.coeff K < 5 := by
  have u := z.sound.bounded w h
  rw [z.limit] at u

  by_contra! l
  apply u.not_ge
  apply Row.le_of_coeff_le
  intro j
  rcases lt_trichotomy j K with e|rfl|e
  · rw [base,Row.coeff_bump_low e];exact Nat.zero_le _
  · rwa [base_coefficient k]
  rw [base_height _ e];exact Nat.zero_le _

theorem Zone.push (z : Zone K A) {c l : ℕ} (p : Push A K c s l) : Zone K (extend A c s l) :=
  z.step le_rfl rfl p.sound

theorem Zone.splice (z : Zone K A) {c u : ℕ} (p : Align A H K c u s s) :
    Zone K (paste A H c u s) :=
  z.step (Nat.le_add_right _ _) rfl p.copy.target

theorem Schedule.preserves (e : Schedule K A B i) (z : Zone K A) : Zone K B := by
  induction e with
  | nil => exact z
  | push p => exact z.push p
  | splice p => exact z.splice p
  | join _ _ a b => exact b (a z)

theorem Schedule.width (e : Schedule K A B i) : A.width ≤ B.width := by
  induction e with
  | nil | push => exact le_rfl
  | splice => exact Nat.le_add_right _ _
  | join _ _ a b => exact a.trans b

/-- Release shortens to the width *before* the last stroke, so 23 columns survive. -/
theorem Zone.release (z : Zone K A) (e : Down K B A) : Zone K B ∧ Strict B K := by
  obtain ⟨W,Z,⟨p⟩,q,t⟩ := e
  obtain ⟨H,c,S,_,⟨v⟩,rfl,lt⟩ := t.nonempty
  obtain ⟨_,a⟩ := edits p
  obtain ⟨_,b⟩ := travel q
  have d := (a.join b).preserves z
  have h := short_strict v.target v.width
  exact ⟨⟨d.width,v.limit.trans d.limit,h.toSound⟩,h⟩

end R5TriTarget
