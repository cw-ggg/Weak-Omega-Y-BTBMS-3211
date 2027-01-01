import R5ZChainZeroContinue

/-! 零支的每个孩子都在最后一对 p、t 处再次付高边，第二次复制宽度为一。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho child)
open OneY.Normalization (push)
noncomputable section
local notation "B" => R5Series.board

def arm (n : ℕ) := child (branch 0 0) n

theorem arm_size (n : ℕ) : (B (arm n)).n = 7+n*2 := by
  rw [arm,R5Series.native _ root.1 root.2,term_n,border]

theorem tip (n : ℕ) : (B (arm n)).Peak (6+n*2) (hi 0) (5+n*2) := by
  induction n with
  | zero =>
    have f : (T 0).Peak 6 (hi 0) 5 := by
      refine ⟨sixth_edge _,?_⟩
      intro g i e
      have l := Table.lt e
      change col (T 0) 6 _ _ at e;rw [sixth] at e
      exact ⟨e.elim And.right (fun z => z.2.2),fun _ => by omega⟩
    rw [arm,R5Series.native _ root.1 root.2,term_zero,R5Series.board,board,tilesAt,term_zero,zero_mul,add_zero,add_zero]
    exact ⟨take_bit.mpr ⟨by decide,take_bit.mpr ⟨by decide,f.bit⟩⟩,
      fun e => f.high (take_bit.mp (take_bit.mp e).2).2⟩
  | succ n ih =>
    have s : Grid.Roll (B (arm n)) (B (arm (n+1))) 5 2 := by
      rw [arm,arm,R5Series.native _ root.1 root.2,R5Series.native _ root.1 root.2]
      exact Grid.roll _ (by decide) _
    have l := s.carry (by omega) ih.bound (by decide) ih.bit
    rw [push_right (by omega)] at l
    rw [Nat.succ_mul,← add_assoc,← add_assoc]
    refine ⟨l,?_⟩
    intro g i e
    obtain ⟨r,z,q,o,h⟩ := s.back (by omega) ih.bound e
    have u := (ih.high q).1
    have v := (shiftMono 5 2).monotone u
    rw [map_left (valid ih.bit) (by decide)] at v
    refine ⟨h.trans v,?_⟩
    intro eq
    obtain rfl := u.eq_or_lt.resolve_right (fun d => by
      have t := shiftMono 5 2 d;rw [map_left (valid ih.bit) (by decide)] at t;exact (h.trans_lt t).ne eq)
    have d := o.cap.trans (s.move.strict.monotone ((ih.high q).2 rfl))
    rwa [push_right (by omega)] at d
end
end R5ZChain.HZY.Zero
