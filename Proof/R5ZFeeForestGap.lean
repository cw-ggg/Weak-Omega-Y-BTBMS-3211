import R5ZFeeForestSlide
/-! 无名根以下的全部严格记录避开旧号间隙。这里只使用有序表、底父及无名根的第二记录。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {u v m f q d r n i j x y k w z : ℕ} {g h : Addr} {a : Item}

theorem first_low (e : Mark u (records A i) none) (t : A h j i) (l : 2 ≤ j) : h ≤ ground := by
  generalize k : records A i = S at e
  cases e with
  | plain =>
    obtain ⟨a,b,_,g⟩ := cell_above t
    rw [k] at b
    obtain rfl := List.mem_singleton.mp b
    exact g
  | early r => exact le_of_not_gt fun g => r.not_ge (l.trans (second_target k t g).1)

structure Thin (A : Table) (u i v : ℕ) : Prop where
  start : u < i
  site : i < v
  bottom : ∀ ⦃x⦄, i ≤ x → x < v → A ground u x
  gap : ∀ ⦃x j h⦄, i ≤ x → x < v → A h j x → 2 ≤ j → j < i → h ≤ ground

theorem Marked.thin (p : Marked A m u v) (o : A.Ordered) (r : Direct A u i) (e : i < v)
    (k : absName A m v i = none) : Thin A u i v := by
  have b := (p.direct e r).bit
  have w := p.shape r e
  rw [k] at w
  have l : ∀ ⦃x⦄, i ≤ x → x < v → A ground u x := by
    intro x a y
    obtain ⟨g,t⟩ := (p.block.span _).mpr ⟨r.1.left.trans_le a,y⟩
    exact Table.lower t (Table.loc b) (ground_le (Table.valid t))
  refine ⟨r.1.left,e,l,?_⟩
  intro x j h a y t f g
  suffices A h j i from first_low w this f
  by_contra no
  have z := l a y
  obtain rfl|a := a.eq_or_lt
  · exact no t
  obtain ⟨v,H,u0,_,s,d⟩ := o a g t no
  have h0 := le_antisymm (first_low w s (f.trans u0.le)) (ground_le (Table.valid s))
  subst H
  apply d
  rcases (r.2 ⟨_,s⟩).lt_or_eq with e|rfl
  · exact (Table.branch z e le_rfl).mpr ((Table.branch b e le_rfl).mp s)
  exact z

theorem Thin.range (p : Thin A u i v) (l : i ≤ x) (r : x < v) (b : a ∈ records A x) :
    u ≤ (ofLex a).1 ∨ (ofLex a).1 < 2 := by
  by_contra! h
  have s := (has a).mp b
  exact (s.later h.1 (p.bottom l r)).not_ge (p.gap l r s.bit h.2 (h.1.trans p.start))

/-- 不更动最初两位，把原挂点 `u` 压到 2。 -/
def shrink (u : ℕ) (k : ℕ) := if k < 2 then k else k-(u-2)

theorem shrink_left (y : 2 ≤ q) (l : q ≤ u) (c : u ≤ k ∨ k < 2) :
    push 2 (u+d-2) (shrink u k) = push q d k := by
  unfold push shrink;split_ifs <;> omega

theorem Thin.row (p : Thin A u i v) (s : Anchors A) (o : A.Ordered) (l : 2 ≤ q) (r : q ≤ u)
    (j0 : i ≤ x) (x0 : x < v) (t : A h j x) :
    (h.map (shrink u)).map (push 2 (u+d-2)) = h.map (push q d) := by
  induction h generalizing x j with
  | sky => rfl
  | tip H k n ih =>
    have w : A (H.tip k n) k x := Table.root t
    have g : i ≤ k ∨ k < 2 := by
      by_contra! b
      have a := le_antisymm (p.gap j0 x0 w b.2 b.1) (ground_le (Table.valid w))
      have z : k = 0 := (Addr.tip.inj a).2.1
      omega
    have y : (H.map (shrink u)).map (push 2 (u+d-2)) = H.map (push q d) := by
      rcases (Table.loc t).prefix with rfl|a
      · rfl
      rcases g with a0|a0
      · exact ih a0 ((Table.lt w).trans x0) a
      rcases s.early o w a0 with k|k <;> cases k <;> rfl
    rw [Addr.map_tip,Addr.map_tip,Addr.map_tip,y,shrink_left l r (g.imp_left (p.start.le.trans ·))]

end
end R5Z.Fee.Pieces.Forest
