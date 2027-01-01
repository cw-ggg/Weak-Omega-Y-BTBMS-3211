import R5ZTipDescentDense
import R5ZSiteTwoTree

namespace R5ZTipDescent
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZTipDepth
open R5ZLiftAcrossOrder (ordered slot_total slot_lt reprice_on)
open Named (Books)
set_option maxHeartbeats 2000000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {A : LiftRun X}
  {S : X → Prop} {b : Books X X} {w : List X} {x y d : X}

omit [LinearOrder X] in
theorem map_root {f k : X → Option X} {n : ℕ} {s u v : Named X X}
    (e : Named.mapAt f k n (.node x u v) = some s) : ∃ t ∈ s.heads, f x = some t := by
  cases n with
  | zero => contradiction
  | succ n =>
    change (f x).bind (fun t => (Named.mapAt f k n u).bind fun j =>
      (Named.mapAt f k n v).bind fun r => some (.node t j r)) = some s at e
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨t,h,_,_,_,_,q⟩ := e
    rw [← Option.some.inj q]
    exact ⟨t,.head _,h⟩

variable (a : Side A F N S) (wf : WellFounded ((· < ·) : {x // F.Fin x} → {x // F.Fin x} → Prop))
  (tree : RenameTree A F N S) (low : ∀ z, ¬ z < A.site.empty)
  (single : ∀ z, F.real z → S z ∧ A.site.tree z = .node z (.tail A.site.empty) (.tail A.site.empty))
include a wf tree low single

/-- 在实际左词上比较。根上的改名可以只覆盖共同册的一部分。 -/
theorem left (v : A.Cover N S F.real b (x :: w)) (c : Books X X)
    (e : F.rename (reprice F b (unionBook b c)) x = some d) (r : F.real y) (l : d < y) :
    ∀ h ∈ R5ZTipDepth.top A (x :: w), h < y := by
  let u := unionBook b c
  have o : b.old ⊆ u.old := by intro z i; simp [u,unionBook,i]
  have p : b.high ⊆ u.high := by intro z i; simp [u,unionBook,i]
  have t : ∀ z ∈ A.site.q.support x, ∃ i < b.old.length + b.high.length, z = F.c.tag i := by
    intro z j
    rw [← a.codec]
    exact (v.full _).mp (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,j⟩)
  have src := v.supply x List.mem_cons_self
  have k := reprice_on a.model v.old.order v.high (ordered _) (ordered _) o p t
  obtain ⟨_,j,s,m⟩ := tree.run _ src _ k
  obtain rfl := Option.some.inj (j.symm.trans e)
  obtain ⟨z,q,g⟩ := a.src.one x src
  have h : z ∈ (A.site.tree x).heads := by rw [g]; exact .head _
  rw [g] at m
  obtain ⟨z',h',run⟩ := map_root m
  have nondec : z ≤ z' := by
    refine stretch a.model wf (k:=slot b u) (n:=b.old.length + b.high.length)
      (fun _ i => slot_total o p i)
      (fun _ _ _ _ i => slot_lt v.old.order v.high (ordered _) (ordered _) i)
      (fun i _ => by rw [reprice,a.model.ready.index,Option.bind_some])
      (a.src.real x src _ h) ?_ run
    rw [← a.query]
    exact fun _ i => t _ (a.sup.head src h i)
  obtain ⟨sy,root⟩ := single _ r
  have below := ((R5ZSiteTwo.tree_cut (P:=fun j => j < y) a.src s sy root low (fun _ => Iff.rfl)).mpr l).2
  rw [R5ZTipDepth.top,g]
  exact List.forall_mem_singleton.mpr (lt_of_le_of_lt nondec (below _ h'))

theorem joint (v : A.Cover N S F.real b w) (old : Tagged F.c b.old) (r : F.Fin y)
    (e : F.dense y = some d) (l : JointLT F b w (plain F y) [d]) :
    ∀ h ∈ R5ZTipDepth.top A w, h < y := by
  obtain ⟨_,_,u,t,k⟩ := l
  cases w with
  | nil => simp [R5ZTipDepth.top]
  | cons z w =>
    cases Table.map_iff.mp u with
    | cons j _ =>
      cases Table.map_iff.mp t with
      | cons i it =>
        cases it
        obtain ⟨real,bound⟩ := right a.model wf r old e i
        have lt := (List.cons_lt_cons_iff.mp k).resolve_right (fun p => List.not_lt_nil _ p.2)
        exact fun _ m => lt_of_lt_of_le (left a wf tree low single v _ j real.1 lt _ m) bound
end R5ZTipDescent
