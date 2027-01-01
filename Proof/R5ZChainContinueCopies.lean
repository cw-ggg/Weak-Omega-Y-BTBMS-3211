import R5ZChainContinueSlide

/-! 高切每一份的整个剩余叶串，在本份首宿主处恰有同一个前驱秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open OneY.Normalization (push)
open Ordinal
variable {T V : Table} {a m k n : ℕ} {s : List ℕ}

theorem Window.stack (p : Window 0 T) : ∃ s, RowStack T 7 T s ∧ Valid T s := by
  obtain ⟨i,u⟩ := p
  obtain ⟨s,_,o,q,_⟩ := descend u
  rw [original] at o
  refine ⟨s,rebase o q ?_,q⟩
  intro h;exact ((Window.base ⟨i,u⟩ (wt_pos h)).same.colEq (by decide : 7 < 8)).symm

theorem Host.shift (o : Host T a) (m : ℕ) :
    (T.take a).Slide (term o.peak m) 5 (m*(a-5)) (T.take a).n := by
  rw [take_n,min_eq_left o.peak.bound.le]
  apply (((((tiles o.peak m).block m le_rfl).restrict (Nat.le_succ _)).source
    ((take_same T a).trans o.peak.down_same.symm))).target (take_same _ _).symm
  intro j h;unfold push border;split <;> omega

theorem Host.cost (o : Host T a) (p : Window 0 T) (m : ℕ) :
    wt (7+m*(a-5)) (term o.peak m) = wt 7 (T.take a) := by
  obtain ⟨s,r,q⟩ := (p.child (.take o.size o.bound)).stack
  obtain ⟨u,v,e⟩ := stack_move (o.shift m) (by decide) (by decide)
    (by rw [term_n,take_n,min_eq_left o.peak.bound.le,border]) r q
  rw [u.value v,exact_cost v,e,r.value q,exact_cost q]

theorem Host.each (o : Host T a) (p : Window 0 T) (l : k ≤ n) :
    wt (7+k*(a-5)) ((term o.peak n).take (a+k*(a-5))) = wt 7 (T.take a) := by
  have e : (term o.peak n).take (border a 5 k) = term o.peak k := by
    rw [term,take_take _ (border_mono _ _ l)]
    exact term_eq o.peak ((tiles o.peak n).lower k l)
      (by rw [size_out];exact (border_mono _ _ l).trans (Nat.le_succ _))
  rw [border] at e;rw [e,o.cost p]

theorem last_stack (o : Host T a) (p : Window 0 T) (n : ℕ) :
    ∃ r, RowStack (term o.peak n) (7+n*(a-5)) (term o.peak n) r ∧
      Valid (term o.peak n) r ∧ cost (term o.peak n) r = wt 7 (T.take a) := by
  obtain ⟨s,r,q⟩ := (p.child (.take o.size o.bound)).stack
  obtain ⟨u,v,e⟩ := stack_move (o.shift n) (by decide) (by decide)
    (by rw [term_n,take_n,min_eq_left o.peak.bound.le,border]) r q
  exact ⟨_,u,v,e.trans ((exact_cost q).symm.trans (r.value q).symm)⟩
end R5ZChainContinue
