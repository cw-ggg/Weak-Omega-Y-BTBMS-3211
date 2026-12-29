import R5SeriesGateMove

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Gate
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open Ordinal
open scoped Ordinal
noncomputable section
variable {A : Table} {r x n : ℕ}

theorem copies (v : Gate A r) (p : A.Peak x G r) (n : ℕ) :
    Gate (term p n) (r+n*(x-r)) ∧ wt (r+n*(x-r)+1) (term p n) = wt (r+1) (A.take x) := by
  induction n with
  | zero => simp only [zero_mul,add_zero,term_zero];exact ⟨v.short p.left,True.intro⟩
  | succ n ih =>
    have u := ih.1.relocate v.cut (Nat.le_add_right _ _)
    have b := move_rank (periodic p n) (by rw [term_n,term_n,border,border,Nat.succ_mul];omega)
      (r:=r+n*(x-r)+1) (by omega) (by have := v.cut;omega) ih.1.crossTail
      (by rw [show r+n*(x-r)+1+(x-r) = r+n*(x-r)+(x-r)+1 by omega];exact u.crossTail)
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ⟨u,by rw [show r+n*(x-r)+(x-r)+1 = r+n*(x-r)+1+(x-r) by omega,← b,ih.2]⟩

theorem copies_more (v : Gate A r) (p : A.Peak x G r) (n : ℕ) :
    Gate (term p (n+1)) (border x r n) ∧
      wt (border x r n+1) (term p (n+1)) = wt (r+1) (A.take x) := by
  rw [border_succ p.left];exact v.copies p _

theorem finish (v : Gate A r) (w : A.n = r+1) (h : ω ^ wt 2 (A.take r) = wt 2 (A.take r)) :
    wt 2 A = OneY.PairPTO.epsilonAbove (wt 2 (A.take r)) := by
  have c : Linked A 2 r := fun ⦃_⦄ l t => v.chain l (t.trans v.wide)
  rw [wt_limit v.mark w le_rfl]
  exact R5TriAnchor.jump_limit h _ (by rw [term_zero])
    (wt_tower v.mark (by decide) v.cross c v.seam)

theorem successor (v : Gate A r) {o : Ordinal.{0}} (t : wt (r+1) A = Order.succ o) :
    ∃ x, A.n = x+1 ∧ wt (r+1) (A.take x) = o ∧ A.Peak x G r := by
  have z : r+1 < A.n := lt_of_not_ge fun k => by rw [wt_empty k] at t;exact (zero_le.trans_lt (Order.lt_succ _)).ne t
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.n ≠ 0)
  rcases active_or A (r+1) x with u|⟨g,i,l,b⟩
  · rw [wt_blank w (by omega) u] at t
    exact ⟨x,w,Order.succ_injective t,v.pop (by omega) w u⟩
  obtain ⟨g,a,p⟩ := (split_last A x).resolve_left (fun e => e b)
  have m := v.crossTail.active p l b
  apply False.elim
  have h : wt (r+1) A ≤ o := by
    rw [wt_limit p w m]
    apply Ordinal.iSup_le
    intro n
    exact Order.lt_succ_iff.mp ((lt_wt (term_step p w m n)).trans_eq t)
  exact (Order.lt_succ _).not_ge (t.ge.trans h)

end
end R5Series.Gate
