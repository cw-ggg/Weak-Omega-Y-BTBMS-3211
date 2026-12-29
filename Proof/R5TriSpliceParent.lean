import YNext.TreeGlue
import R5TriAbsorbParent

namespace YNext.TreeBook.Align
open OmegaY
open OmegaY.PTO (old_lt old_ge old_cut old_strict)
variable {F H : Frame} {K c u x y z : ℕ} {s b : Row}
variable (P : Align F H K c u b b)
local notation "D" => paste F H c u b
local notation "f" => OmegaY.PTO.old c u

theorem splice_left_max (h : y < u) : MaxIn D s x y ↔ MaxIn F s x y :=
  MaxIn.congr fun _ => left h

theorem splice_left_none (h : y < u) : NoIn D s y ↔ NoIn F s y :=
  NoIn.congr fun _ => left h

include P

theorem splice_low_arrow (h : s < b) : (D).arrow s x u ↔ F.arrow s x u := by
  rcases lt_or_ge x c with p|p
  · have a := P.right x c (s := s)
    rwa [old_lt p, old_cut P.cu, P.edit.earlier p, P.at_base h.le p] at a
  rcases lt_or_ge x u with q|q
  · have a := P.cross p q (y := c) le_rfl (s := s)
    rw [old_cut P.cu] at a
    exact a.trans ⟨And.left, fun e => ⟨e,h,.inl rfl⟩⟩
  exact iff_of_false (fun e => q.not_gt (P.shape e).1) (fun e => q.not_gt (P.orig.shape e).1)

theorem splice_low_max (h : s < b) : MaxIn D s x u ↔ MaxIn F s x u :=
  MaxIn.congr fun _ => P.splice_low_arrow h

theorem splice_low_none (h : s < b) : NoIn D s u ↔ NoIn F s u :=
  NoIn.congr fun _ => P.splice_low_arrow h

/-- The source of a high seam arrow is strictly before the cut, hence fixed. -/
theorem splice_high_arrow (h : b ≤ s) : (D).arrow s x u ↔ F.arrow s x c := by
  rcases lt_or_ge x c with p|p
  · have a := P.right x c (s := s)
    rwa [old_lt p, old_cut P.cu, P.edit.earlier p] at a
  refine iff_of_false (fun e => ?_) (fun e => p.not_gt (P.orig.shape e).1)
  have a := P.cross p (P.shape e).1 (y := c) le_rfl (s := s)
  rw [old_cut P.cu] at a
  exact h.not_gt (a.mp e).2.1

theorem splice_high_max (h : b ≤ s) : MaxIn D s x u ↔ MaxIn F s x c := by
  have a := fun z => P.splice_high_arrow (x := z) h
  exact ⟨fun q => ⟨(a _).mp q.edge,fun _ e => q.greatest ((a _).mpr e)⟩,
    fun q => ⟨(a _).mpr q.edge,fun _ e => q.greatest ((a _).mp e)⟩⟩

theorem splice_high_none (h : b ≤ s) : NoIn D s u ↔ NoIn F s c :=
  forall_congr' fun _ => not_congr (P.splice_high_arrow h)

/-- A crossing source is strictly below the image of c. -/
theorem splice_dominate (h : c < y) (e : (D).arrow s z (f y)) :
    ∃ x, H.arrow s x y ∧ z ≤ f x := by
  rcases P.division z with ⟨x,rfl⟩|⟨p,q⟩
  · exact ⟨x,(P.right _ _).mp e,le_rfl⟩
  exact ⟨c,((P.cross p q h.le).mp e).2.2.resolve_left h.ne,
    q.le.trans_eq (old_cut P.cu).symm⟩

theorem splice_right_max (h : c < y) : MaxIn D s (f x) (f y) ↔ MaxIn H s x y := by
  constructor
  · intro q
    exact ⟨(P.right _ _).mp q.edge, fun _ e =>
      (old_strict c u).le_iff_le.mp (q.greatest ((P.right _ _).mpr e))⟩
  intro q
  refine ⟨(P.right _ _).mpr q.edge,?_⟩
  intro z e
  obtain ⟨t,g,l⟩ := P.splice_dominate h e
  exact l.trans ((old_strict c u).monotone (q.greatest g))

theorem splice_right_cases (h : c < y) (q : MaxIn D s z (f y)) :
    ∃ x, z = f x ∧ MaxIn H s x y := by
  obtain ⟨x,e,l⟩ := P.splice_dominate h q.edge
  have k := le_antisymm l (q.greatest ((P.right _ _).mpr e))
  exact ⟨x,k,(P.splice_right_max h).mp (k ▸ q)⟩

theorem splice_right_none (h : c < y) : NoIn D s (f y) ↔ NoIn H s y := by
  refine ⟨fun n x e => n _ ((P.right x y).mpr e),?_⟩
  intro n z e
  obtain ⟨x,g,_⟩ := P.splice_dominate h e
  exact n x g

end YNext.TreeBook.Align
