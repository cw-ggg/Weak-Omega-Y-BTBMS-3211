import R5WBlocksStandard

/-! A bounded triple guard on all outer records, independent of weak
monotonicity of siblings. A single word bound covers three source words. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Geo Second Classical R5KProgram R5WHistory
open scoped R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g t : Raw.Func}

def Triple (r : N → N → Prop) (a b c : N) := ¬r a a ∧ (r a b → r b c → r a c) ∧
  (¬r a b → ¬r b c → ¬r a c)

def Guard (u : N) := ∀ x ≤ u, ∀ i < len R x, roots.sees R x i →
  ∀ y ≤ u, ∀ j < len R y, roots.sees R y j →
  ∀ z ≤ u, ∀ k < len R z, roots.sees R z k →
  Triple (OuterLT R D) (R.pair x i) (R.pair y j) (R.pair z k)

theorem guard_pr : Raw.PRPred (fun B u => Guard B D u) := by
  have a := Raw.PR.id.left.left
  have b := Raw.PR.id.left
  have q := Raw.PR.id.right
  have v := a.left.left.right
  have w := a.left.right
  have x := v.pair w
  have y := a.right.pair b.right
  have z := b.right.pair q
  have r := x.comp b
  have s := y.comp b
  have p := outer_pr D r s
  have l := outer_pr D s z
  have h := outer_pr D r z
  have tri := (outer_pr D r r).neg.and ((p.imp (l.imp h)).and (p.neg.imp (l.neg.imp h.neg)))
  have rule := (roots.test.pre z).imp tri
  have endZ := (rule.allBound (len_pr q)).allBound a.left.left.succ
  have endY := (((roots.test.pre z).imp endZ).allBound (len_pr q)).allBound a.succ
  refine ((((roots.test.pre z).imp endY).allBound (len_pr q)).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V B u
  simp only [Guard,Triple,Scan.sees,B.left_pair,B.right_pair,B.s,B.M.lt_next_iff]

theorem guard_std (u : Nat) : Guard StdM D u := by
  intro x _ i a p y _ j b q z _ k c h
  let r := StdM.pair x i
  let s := StdM.pair y j
  let t := StdM.pair z k
  have rx : Standard.Root r := ⟨by simp [Standard.base,r,StdM.left_pair,StdM.right_pair,a],p⟩
  have ry : Standard.Root s := ⟨by simp [Standard.base,s,StdM.left_pair,StdM.right_pair,b],q⟩
  have rz : Standard.Root t := ⟨by simp [Standard.base,t,StdM.left_pair,StdM.right_pair,c],h⟩
  let n := 2 * (Standard.base r + Standard.base s + Standard.base t)
  change Triple (OuterLT StdM D) r s t
  rw [Triple,Standard.lt_text D r r n rx (by unfold n;omega),
    Standard.lt_text D r s n ry (by unfold n;omega),Standard.lt_text D s t n rz (by unfold n;omega),
    Standard.lt_text D r t n rz (by unfold n;omega)]
  exact ⟨lt_irrefl _,lt_trans,fun a b => not_lt.mpr ((not_lt.mp b).trans (not_lt.mp a))⟩

def orderAudit : Extra m := ⟨fun B x => Guard B D x,guard_pr D,fun _ _ => guard_std D _⟩
end
end R5WBlocks
