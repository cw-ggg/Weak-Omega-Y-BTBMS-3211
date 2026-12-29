import R5SeriesFigureCopy

/-! 末 8 初始化任意长度的公开双头图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Figure
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Stamp dbl)
open R5Series.Ord (V Jk)
noncomputable section

theorem start (K n : ℕ) : Shape K (term (eight_peak (K+1)) n)
    (code (child (V (K+1) 2) n)).columns := by
  have c : Cross (board (eight (K+1))) 2 1 := high_cross _
  have a := eight_attach (K+1)
  have s (i : ℕ) : (code (child (V (K+1) 2) i)).columns.length = 3+i := by
    rw [Ord.Vcols,Ord.Jcols,List.length_append,List.length_map,List.length_range];rfl
  induction n with
  | zero =>
    have m : 1 ≤ K+2 := by omega
    have d : term (eight_peak (K+1)) 0 = beginAt (K+2) := by rw [term_zero];exact high_head _
    refine ⟨(s 0).symm.le,by rw [d,begin_n m,s],by rw [d,take_long (by rw [begin_n m])],
      by rw [List.take_of_length_le (s 0).le,Ord.Vstart],c.next _ (by decide) _,a.next _ (by decide) _,?_⟩
    intro j l u
    rw [s] at u
    obtain rfl : j = 2 := by omega
    rw [d,Ord.Vstart,Ord.Jcols]
    have w : Layer.EndPoint (beginAt (K+2)) 4 2 := by
      refine ⟨begin_peak m,le_rfl,(begin_seam m le_rfl).mpr ⟨rfl,rfl⟩,?_⟩
      intro h i l b
      exact ⟨((begin_seam m l).mp b).1,((begin_seam m l).mp b).2.le⟩
    exact ⟨0,0,.of_basic w (begin_low m),.inl rfl,.inl rfl,rfl⟩
  | succ n ih =>
    have e : R5PointAnchor.seam 2 n = dbl (2+n) (2+n) := by
      unfold dbl;rw [show 2+n+1 = 3+n by omega];rfl
    rw [Ord.Vstep,e]
    refine Shape.append ?_ (by rw [s,unit_width];omega) (c.next _ (by decide) _)
      (a.next _ (by decide) _) ?_ (.inr (by omega)) (.inr (by omega))
    · rw [s,show 3+n+2=5+n by omega,unit_head];exact ih
    rw [s,show 3+n+2=5+n by omega,show 2+n+2=4+n by omega];exact eight_end _ _

end
end R5Series.Figure
