import R5ZChainContinueExact

/-! 空宿主的高切在每个正份数上保留强数字条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open Ordinal
variable {T : Table} {v : GeneratedExpr} {i a x k m j : ℕ} {s : List ℕ}

theorem drained (p : Drain k (row 0 (i+1)) 7 v a) : Reach 7 (board v) (Blocks.B 0 (i+1)) := by
  have q := (Payment.leafs 0 i).1
  have b : Valid (board (row 0 (i+1))) [7] := by rw [row,Blocks.board_eq];exact q
  obtain ⟨s,e⟩ := p.trace b
  rw [row,Blocks.board_eq] at e
  exact ((init 0 (i+1)).along q e).1

theorem drained_base (p : Drain k (row 0 (i+1)) 7 v a) : Base (board v) := by
  have h := p.data
  exact Window.base ⟨i,drained p⟩ (wt_pos (by omega))

theorem later (p : Drain k (row 0 (i+1)) 7 v a) : 8 ≤ a := by
  obtain ⟨_,e,_⟩ := p.data
  have b := p.keep (active _ _).1 (by decide) (active 0 i).2
  omega

theorem Base.copy (b : Base T) (p : T.Peak a (R5ZChain.hi 0) 5) (l : 8 ≤ a)
    (near : T G 6 a) (m : ℕ) : Base (term p m) := by
  refine ⟨(term_cut p m l).trans b.head,?_⟩
  intro j f z
  rcases lt_or_ge j a with g|g
  · exact (term_pre _ _ g).mpr (b.link f (g.trans p.bound))
  have r : p.down G 6 a := (p.lower_iff (R5ZChain.GL.trans (R5ZChain.LH 0))).mpr near
  have k : term p m G 6 a := take_bit.mpr ⟨(g.trans_lt z).trans_eq (term_n _ _),
    ((tiles p m).start (Nat.lt_succ_self _)).mpr r⟩
  rcases g.eq_or_lt with rfl|g
  · exact k
  cases m with
  | zero => rw [term_n,border,zero_mul,add_zero] at z;omega
  | succ m =>
    have d := periodic p m
    have t : j-(a-5) < (term p m).n := by rw [term_n,border,Nat.succ_mul] at z;rw [term_n,border];omega
    have y : term p m G 5 (j-(a-5)) := by
      have c : T G 5 6 := b.same (by decide : 6 < 8) |>.mpr (by
        rw [← original];exact Blocks.near 0 0 5 (by decide) (by rw [Blocks.shape];decide))
      have u : Linked T 5 a := by
        intro i e h
        rcases (show 6 ≤ i by omega).eq_or_lt with rfl|f
        · exact c
        exact Table.trans c (b.link f (h.trans p.bound)) le_rfl
      exact links p (by decide) ((p.lower_iff (R5ZChain.GL.trans (R5ZChain.LH 0))).mpr
        (Table.trans c near le_rfl)) u _ (by omega) t
    have s := d.carry t y
    rw [map_left (valid y) (by decide : G.size ≤ 5),push_at,push_right (by omega),
      show 5+(a-5) = a by omega,Nat.sub_add_cancel (by omega)] at s
    exact Table.trans k s le_rfl

theorem all_children (i k m : ℕ) :
    wt 4 (board (OmegaY.PTO.child (terminal 0 i k) m)) = rho (OmegaY.PTO.child (terminal 0 i k) m) ∧
    R5Global.Layers.Eps.Limit (rho (OmegaY.PTO.child (terminal 0 i k) m)) := by
  obtain ⟨a,r⟩ := end_at 0 i k
  have v := Zero.endpoint r
  apply Base.exact
  rw [R5Series.native _ v.1 v.2]
  exact (drained_base r).copy v.2 (later r) ((drained_base r).link (by have := later r;omega) v.2.bound) _

theorem gate_exact (i k : ℕ) : wt 4 (board (gate 0 i k)) = rho (gate 0 i k) := (all_children i k 1).1
end R5ZChainContinue
