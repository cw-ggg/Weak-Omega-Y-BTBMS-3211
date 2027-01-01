import R5ZChainContinueCopies

/-! 最右根 p、直接末端 t 和整个叶串在高切下的保持性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5ZChain (hi)
open OneY.Normalization (push)
open Ordinal
variable {T V : Table} {a m k n p d x j : ℕ} {s : List ℕ}

structure Arm (T : Table) (p : ℕ) (r : ℕ := 4) : Prop where
  begin : r+1 ≤ p
  root : T.Peak p (bare r 1) r
  tip : T.Peak (p+1) (bare r 1) p
  length : p+2 ≤ T.n
  first : p+2 < T.n → T.Peak (p+2) (bare r 1) p
  stack : ∃ s, RowStack T (p+2) T s ∧ Valid T s

theorem arm_start (i : ℕ) : Arm (Blocks.B 0 (i+1)) 5 := by
  have c := (Blocks.front 0 (i+1)).trans (Blocks.front 0 0).symm
  rw [original] at c
  have h : (board (Zero.arm 0)).Same source 7 := by
    rw [Zero.arm,R5Series.native _ Zero.root.1 Zero.root.2];exact term_pre _ _
  refine ⟨le_rfl,?_,?_,by rw [Blocks.shape];omega,?_,Window.stack ⟨i,.refl⟩⟩
  · exact (R5ZChainArms.base_peak 0).transport (h.trans (c.symm.restrict (by decide)) (by decide : 5 < 7))
  · exact (Zero.tip 0).transport (h.trans (c.symm.restrict (by decide)) (by decide : 6 < 7))
  intro _;exact Zero.root.2.transport (c.symm (by decide : 7 < 8))

variable {r : ℕ}

theorem peak_move (v : T.Slide V p d n) (u : r+1 ≤ p) (l : x < n) (q : T.Peak x (bare r 1) p) :
    V.Peak (x+d) (bare r 1) (p+d) := by
  have e := (v.restrict l).peak (.push q.left _) q
  rw [push_right q.left.le,push_at,map_left (valid q.bit) (show (bare r 1).size ≤ p from u)] at e
  exact e

theorem Arm.inner (o : Arm T p r) (e : Edge (p+2) V T) : Arm V p r := by
  obtain ⟨r,u,q⟩ := o.stack
  obtain ⟨s,h⟩ := u.back q e
  have w := (u.step h).2
  have f := (move q h).1
  have eq : V.Same T (p+2) := by
    have z := stable (.single e)
    exact (take_same V _).symm.trans (by rw [z];exact take_same _ _)
  have t (l : p+2 < V.n) : col V (p+2) = col T (p+2) := by
    cases e with
    | take _ _ => rw [take_n] at l;exact (take_same _ _).colEq (lt_min_iff.mp l).1
    | copy _ q m b g => rw [term_eq q b g];exact (term_pre _ _).colEq (m.trans_lt q.left)
  refine ⟨o.begin,o.root.transport (eq.symm (by omega : p < p+2)),
    o.tip.transport (eq.symm (by omega : p+1 < p+2)),wide (.single e) o.length,?_,s,rebase w f (fun h => (t h).symm),f⟩
  intro l
  have r : p+2 < T.n := by cases e with
    | take y _ => rw [take_n] at l;omega
    | copy _ q m => exact m.trans_lt (q.left.trans q.bound)
  apply (o.first r).transport
  intro g i;change col T _ _ _ ↔ col V _ _ _;rw [t l]
end R5ZChainContinue
