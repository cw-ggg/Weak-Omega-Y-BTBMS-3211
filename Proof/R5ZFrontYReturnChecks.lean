import R5ZFrontYReturn
import R5ZFeeRelativeInner

/-! Check an actual nonempty double-bare occurrence and a public high failure. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree.Mixed.Positive
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontGate
open R5ZHeadWF (yFace)
open R5ZZoneYRun (fullHead supportLeaves)

/-- The physical column at 4 of the nine-digit grid. Only the columns and the
    literals are used, with no invocation of the outer grid's local permission. -/
theorem retained_example : ∃ s t : Expr, Written s [4,11,19,31,62,93,102] ∧
    t.val = [1,2,4,10,35,60,63] ∧ SlotMax (code s) 4 2 secondRow ∧ Layout s t 2 ∧
    ∀ j, ¬ (code s).Over 2 2 j := by
  obtain ⟨s,e,a,_,r⟩ := Cert.actual_grid true
  obtain ⟨t,b,_,_,u⟩ := Cert.inner_grid
  have w : Written s [4,11,19,31,62,93,102] := by
    refine ⟨e,syntax_iff.mpr ⟨Cert.stable,?_⟩⟩
    intro m l i
    rw [show Letter.SupportY.scan [4,11,19,31,62,93,102] = [] by decide +kernel] at i
    contradiction
  have z : SlotMax (code s) 4 2 secondRow := by
    have m : ∀ v ∈ Cert.table true 4, v.2 = 2 → v.1 ≤ secondRow := by decide +kernel
    exact ⟨by rw [a,Cert.bit];decide +kernel,fun ⦃g⦄ y => m (g,2) (by rw [a] at y;exact y) rfl⟩
  have l : Layout s t 2 := by
    apply Layout.endAt 4 (by rw [len,b];rfl) (by rw [len,len,b,e];decide)
    · intro x k v
      rw [r _ (by omega),u _ (by omega)]
      have y : ∀ x ∈ List.range' 3 4, Cert.symbol (Cert.table true) (x+2) =
          (Cert.symbol Cert.smaller x).map (moved 2 2) := by decide +kernel
      exact y x (List.mem_range'_1.mpr (by omega))
    intro i g y
    have k := Table.bound y
    rw [code_n,len,e] at k;exact (lt_irrefl 9 k).elim
  have g : Letter.Double [4,10,35,60,63] := ⟨_,rfl,by decide⟩
  exact ⟨s,t,w,b,z,l,(anchor_iff w z.bit b g l).mpr (by decide +kernel)⟩

/-- Shape, separation, all charged D entrances, and even sibling order do not
    imply visibility. The missing condition here is a public high comparison. -/
theorem public_counterexample : ∃ s : Expr, Written s [4,9,19,40] ∧
    Frontier.Earlier yRun yFace (fun _ => False) [4,9,19,40] ∧ (∀ P, Entries s P) ∧
    Tree.Review s 3 1 4 publicRow ∧ Live (code s) 3 1 publicRow ∧
    ¬ Bound (code s) 3 1 ∧ ¬ Retreat s ∧ ¬ R5ZRenameY.Visible [4,9,19,40] := by
  obtain ⟨s,e,k,f,t,_,_,_,_,r,_⟩ := Sample.negative
  have w : Written s [4,9,19,40] := by
    refine ⟨e,syntax_iff.mpr ⟨⟨by decide,?_⟩,?_⟩⟩
    · simp only [Outer.Y.good];decide +kernel
    intro m l i
    rw [show Letter.SupportY.scan [4,9,19,40] = [] by decide +kernel] at i
    contradiction
  obtain ⟨g,p,u⟩ := first_live w r.1 f
  obtain rfl := le_antisymm (p.top.high t.bit) (t.high p.top.bit)
  refine ⟨s,w,?_,?_,r,p,u,fun l => (by decide : 3 ≠ 2) (reduce_first w l f).1,
    fun v => (choose_iff.mpr ⟨_,_,_,f⟩) ((visible_local w).mp v)⟩
  · have a : Tagged Codec.words (supportLeaves [4,9,19,40]) := by
      rw [show supportLeaves [4,9,19,40] = [] by decide +kernel];intro _ m;contradiction
    exact fun _ => frontier w.shape a (U:=fun _ => False) (fun _ h => h.elim)
  intro P d l top _
  have b := (Table.bound top.bit).trans_eq (code_n _)
  rw [len,e] at b
  have a := l.earlier
  have v : ∀ i ∈ List.range' 3 3, (publicRow,2) ∈ Sample.grid false i := by decide +kernel
  exact (public_lt.not_ge (top.high (by rw [k];exact v _ (List.mem_range'_1.mpr (by simp at b;omega))))).elim
end R5ZFrontYReturn
