import R5SeriesIterate

/-! 以双层公开点为出口的段。只记录出口、公共底行和内部局部秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {r x a n i j : ℕ} {h g : Addr}

structure Gate (A : Table) (r : ℕ) : Prop where
  wide : r < A.n
  cross : Cross A 2 1
  chain : Linked A 2 A.n
  mark : A.Peak r (bare 2 0) 2
  seam : ∀ {h i}, 2 ≤ i → (mark.down h i r ↔ h = G ∧ i = 2)
  tail : ∀ {h i j}, 2 ≤ i → i ≤ r → r < j → j < A.n →
    (A h i j ↔ h = G ∧ (i = 2 ∨ i = r))

namespace Gate

theorem cut (v : Gate A r) : 2 < r := v.mark.left

theorem short (v : Gate A r) (l : r < x) : Gate (A.take x) r := by
  have p : (A.take x).Peak r (bare 2 0) 2 := v.mark.transport ((take_same _ _).symm l)
  refine ⟨lt_min l v.wide,v.cross.take _,?_,p,?_,?_⟩
  · intro i y t;exact take_bit.mpr ⟨(lt_min_iff.mp t).1,v.chain y (lt_min_iff.mp t).2⟩
  · intro h i t
    rw [p.right_iff t,take_bit,and_iff_right l,← v.mark.right_iff t];exact v.seam t
  intro h i j t b s u
  have z := lt_min_iff.mp u
  rw [take_bit,and_iff_right z.1];exact v.tail t b s z.2

theorem crossTail (v : Gate A r) : Cross A (r+1) 1 := by
  intro g i j l m t
  rcases lt_or_ge i 2 with b|b
  · exact v.cross b (v.cut.le.trans (by omega)) t
  exact ⟨((v.tail b (Nat.le_of_lt_succ l) m (bound t)).mp t).1,Nat.one_pos⟩

theorem pop (v : Gate A r) (l : r < x) (w : A.n = x+1)
    (b : ∀ {g i}, r+1 ≤ i → ¬ A g i x) : A.Peak x G r := by
  have s := v.cut
  refine ⟨(v.tail s.le le_rfl l (by omega)).mpr ⟨rfl,.inr rfl⟩,?_⟩
  intro g i t
  rcases lt_or_ge i 2 with u|u
  · exact ⟨(v.cross u (by omega) t).1.le,fun _ => by omega⟩
  rcases le_or_gt i r with z|z
  · exact ⟨((v.tail u z l (bound t)).mp t).1.le,fun _ => z⟩
  exact (b z t).elim

theorem advance (v : Gate A r) (p : A.Peak x h a) (l : r+1 ≤ a) (n : ℕ) :
    Gate (term p n) r := by
  have s := v.cut
  have z := p.left
  have w : r < (term p n).n := by rw [term_n]; exact (l.trans z.le).trans (border_ge _ _ _)
  have q : (term p n).Peak r (bare 2 0) 2 :=
    v.mark.transport ((term_pre p n).symm (by omega : r < x))
  refine ⟨w,v.cross.next p (by omega) n,?_,q,?_,?_⟩
  · intro i y t
    rcases lt_or_ge i (r+1) with b|b
    · exact (term_pre _ _ (by omega : i < x)).mpr (v.chain y (by have := p.bound;omega))
    obtain ⟨j,c,d,e⟩ := inherited p l b (t.trans_eq (term_n _ _))
    exact (e (by omega : 2 < r+1)).mpr (v.chain (by omega) (d.trans p.bound))
  · intro h i t
    rw [q.right_iff t,term_pre _ _ (by omega : r < x),← v.mark.right_iff t]
    exact v.seam t
  intro g i j t b c u
  obtain ⟨k,d,y,e⟩ := inherited p l c (u.trans_eq (term_n _ _))
  exact (e (by omega)).trans (v.tail t b d (y.trans p.bound))

theorem reach (v : Gate A r) {o : Ordinal.{0}} (t : o ≤ wt (r+1) A) :
    ∃ B, Gate B r ∧ B.take r = A.take r ∧ wt (r+1) B = o ∧
      wt 2 B ≤ wt 2 A ∧ (o < wt (r+1) A → wt 2 B < wt 2 A) := by
  induction A using (wf (r+1)).induction with
  | h A ih =>
    rcases t.eq_or_lt with e|l
    · exact ⟨A,v,rfl,e.symm,le_rfl,fun b => (b.ne e).elim⟩
    have f : ∃ C, Edge (r+1) C A ∧ o ≤ wt (r+1) C := by
      by_contra! bad
      exact l.not_ge (wt_le bad)
    obtain ⟨C,k,m⟩ := f
    have z : Gate C r ∧ C.take r = A.take r ∧ Edge 2 C A := by
      have d := v.cut
      cases k with
      | take w u => exact ⟨v.short u,take_take _ (by omega),.take w (by omega)⟩
      | copy w p u b a =>
        rw [term_eq p b a]
        exact ⟨v.advance p u _,term_cut _ _ (by have := p.left;omega),term_step p w (by omega) _⟩
    obtain ⟨B,u,m',b',c,_⟩ := ih _ k z.1 m
    exact ⟨B,u,m'.trans z.2.1,b',c.trans (lt_wt z.2.2).le,fun _ => c.trans_lt (lt_wt z.2.2)⟩

end Gate
end
end R5Series
