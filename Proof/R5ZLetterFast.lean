import R5ZLetterScan

/-! 四个实际停止分支，不使用标准化、秩比较或试探作为验收条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p j : ℕ}

def Fast (w r : Expr) := if w.val = [1,2] then r = w else
  ((∃ a, w.val = 1 :: 2 :: 4 :: a) ∧ r = w) ∨
  (∃ s x, ExactCopy s w x ∧ ((AboveB w (x+1) ∧ r = s) ∨
    (¬AboveB w (x+1) ∧ r.val = s.val ++ w.val.tail))) ∨
  (∃ s t x a, ExactCopy s t x ∧ w.val = t.val ++ 4 :: a ∧ r.val = s.val ++ w.val.tail) ∨
  (∃ s t x p, ∃ g : Pause s t w x p, r.val = (s.val ++ [s.val[p]'g.old + 1]) ++
    (if len w = len t+1 ∧ w.val[len t]'g.fresh = t.val[p+1]'g.parent.path.lt+1 then [] else w.val.tail))

theorem fast_normal (u : Strong w) (q : Relative w) : Fast w r ↔ normal w = r := by
  have h : w.val ≠ [1,2] := by intro e;have := u.wide;unfold len at this;rw [e] at this;contradiction
  rw [Fast,if_neg h]
  constructor
  · rintro (⟨⟨a,e⟩,rfl⟩|⟨s,x,b,⟨l,rfl⟩|⟨l,e⟩⟩|⟨s,t,x,a,b,f,e⟩|⟨s,t,x,p,g,e⟩)
    · exact (crown_four_iff u q).mpr (by rw [e];rfl)
    · exact (b.finish q).1 l
    · exact Subtype.ext (((b.finish q).2 l).trans e.symm)
    · exact Subtype.ext ((b.stop_four u q ⟨_,f⟩).trans e.symm)
    · exact Subtype.ext ((g.finish u q).trans e.symm)
  rintro rfl
  rcases exit_total u q with ⟨a,e⟩|⟨s,x,b⟩|⟨s,t,x,a,b,f⟩|⟨s,t,x,p,g⟩
  · exact .inl ⟨⟨_,e⟩,(crown_four_iff u q).mpr (by rw [e];rfl)⟩
  · refine .inr (.inl ⟨_,_,b,?_⟩)
    by_cases l : AboveB w (x+1)
    · exact .inl ⟨l,(b.finish q).1 l⟩
    exact .inr ⟨l,(b.finish q).2 l⟩
  · exact .inr (.inr (.inl ⟨_,_,_,_,b,f,b.stop_four u q ⟨_,f⟩⟩))
  exact .inr (.inr (.inr ⟨_,_,_,_,g,g.finish u q⟩))

theorem fast_primitive (u : w.val = [1,2] ∨ Strong w) (q : Relative w) : Fast w r ↔ Primitive w r := by
  rcases u with h|h
  · rw [Fast,Primitive,if_pos h,if_pos h]
  exact (fast_normal h q).trans ((normal_iff w r).trans (primitive_iff h q).symm)

theorem fast_sound (u : w.val = [1,2] ∨ Strong w) (q : Relative w) (f : Fast w r) :
    Generated r ∧ rank r = rank w := primitive_sound u q ((fast_primitive u q).mp f)

theorem fast_exists (u : w.val = [1,2] ∨ Strong w) (q : Relative w) : ∃! r, Fast w r := by
  simp only [fast_primitive u q];exact primitive_exists u q

theorem fast_inverse (e : Epsilon s) : DirectStrong s t ↔ Strong t ∧ Relative t ∧ Fast t s := by
  rw [primitive_inverse e]
  exact and_congr_right fun u => and_congr_right fun q => (fast_primitive (.inr u) q).symm
end R5Z.Letter
