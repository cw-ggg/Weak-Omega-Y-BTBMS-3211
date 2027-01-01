import R5ZLetterAlgorithm

/-! 用逐格图陈述 `value` 的弱侧叶入口。 -/
set_option autoImplicit false
namespace R5Z.Letter
open OmegaY.Normalization Scale
open OmegaY.Expansion Dynamics
variable {s t : Expr} {w v : Blocks}

def DirectLetters (s : Expr) (w : Blocks) :=
  if (headWord s).val = [1,2] then w = chunks s else
    ∃ d, DirectCap (headWord s) d ∧ w = addCap d (chunks s)

def Entry (s : Expr) (w : Blocks) := ∃ t, DirectStrong s t ∧ DirectLetters t w

theorem direct_letters (u : Strong s) : DirectLetters s w ↔ Letters s w := by
  unfold DirectLetters Letters
  split
  · rfl
  next h => simp only [direct_cap ((decompose u).2.2.2.resolve_left h)]

theorem entry_iff (e : Epsilon s) : Entry s w ↔ Encode s w := by
  unfold Entry Encode
  refine exists_congr fun t => ?_
  rw [direct_strong e]
  exact and_congr_right fun y => direct_letters ((strong_iff e).mp y).1

theorem entry_total (e : Epsilon s) : ∃! w, Entry s w := by
  simp only [entry_iff e];exact encode_total e

theorem entry_spec (e : Epsilon s) (p : Entry s w) :
    Pieces w ∧ Sorted w ∧ w ≠ [] ∧ Admissible w := by
  have y := (entry_iff e).mp p
  obtain ⟨b,c⟩ := encode_spec e y
  obtain ⟨_,_,_,j,u,q,_⟩ := read_iff.mpr ⟨e,y⟩
  exact ⟨b,encode_sorted e y,c,b,encode_sorted e y,_,j,u,q⟩

theorem entry_inverse : Read w s ↔ Epsilon s ∧ Entry s w := by
  rw [read_iff];exact and_congr_right fun e => (entry_iff e).symm

theorem entry_order (e : Epsilon s) (h : Epsilon t) (p : Entry s w) (q : Entry t v) :
    Dynamics.Lex s t ↔ Before w v :=
  encode_order e h ((entry_iff e).mp p) ((entry_iff h).mp q)

theorem entry_image : Admissible w ↔ ∃! s, Epsilon s ∧ Entry s w := by
  simp only [←entry_inverse,read_iff];exact image_iff

theorem entry_rank (e : Epsilon s) (h : Epsilon t) (p : Entry s w) (q : Entry t v) :
    OmegaY.Normalization.rank s < OmegaY.Normalization.rank t ↔ Before w v := by
  have f : normal s = s := (normal_iff _ _).mpr ⟨e.1,rfl⟩
  have g : normal t = t := (normal_iff _ _).mpr ⟨h.1,rfl⟩
  rw [←OmegaY.Normalization.lt_iff,f,g];exact entry_order e h p q
end R5Z.Letter
