import R5ZHZYCoverProject
/-! 只在旧部的受检顶点子集上重建旧下降图。沿用 R5WSeedOld 的坍缩及迭代。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZHZYCover.Screen
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HeadClock R4Forest R5WDescent R5WCode R5WRead R5WSeed
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable (F : Screen) {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}

theorem kept (names : BareRun.Named H) :
    ∃ s : Old V, (∀ x, Mem (part V) x s → Mem (part V) x (NatPlus.wObj H)) ∧
      ∀ i, Mem (part V) (OldInduction.old H i) s ↔ F.vertex (Tests V) i := by
  obtain ⟨s,sub,v⟩ := vertices decoder names
  let j := indexOf F.bit.program
  let f := BareRun.formula j
  let q := Formula.and (bel 0 6) (f.form 1 0 0)
  have fr : ¬q.free false 2 := by
    have t := f.slots 1 0 0 2
    simp only [q,free,bel]
    grind
  obtain ⟨t,h⟩ := H.model.separate q (.both (.mem _ _) (f.small _ _ _)) fr
    (update (fun _ => NatPlus.wObj H) 6 s) (fun _ _ => False)
  refine ⟨t,fun x m => ((h x).mp m).1,fun i => ?_⟩
  rw [h,update_of_ne (by decide : (1:ℕ) ≠ 6),and_iff_right (NatPlus.mem H i)]
  simp (disch := decide) only [q,bel,Real,f.read,update_self,update_of_ne]
  exact and_congr (v i) (names.ok j i i)

theorem rebuild_words (names : BareRun.Named H)
    {f : Num V → Num V} (w : Calc H {nat} f) (inside : ∀ i, F.vertex (Tests V) (f i))
    (desc : letI := numOrder H; ∀ i j, i < j → F.lower (Tests V) (f j) (f i)) :
    letI := numOrder H
    ∃ d : Num V → Num V, Admissible H (OldInduction.old H ∘ d) ∧
      (∀ i, F.vertex (Tests V) (d i)) ∧ ∀ i j, i < j → F.lower (Tests V) (d j) (d i) := by
  letI := numOrder H
  obtain ⟨A,h,_⟩ := names.arithmetic
  obtain ⟨s,sub,vert⟩ := F.kept names
  let t := indexOf decoder.compare.program
  obtain ⟨r,rel⟩ := TestGraphs.relation H.model (BareRun.formula t) (NatPlus.wObj H)
  have edge (i j) : Graph.Entry (part V) r (OldInduction.old H i) (OldInduction.old H j) ↔
      Tests V t i j := by
    rw [rel,and_iff_right (NatPlus.mem H i),and_iff_right (NatPlus.mem H j)]
    exact names.ok _ _ _
  have no := refute_min H (s := s) (r := r) w (fun i => (vert _).mpr (inside i))
    (fun i => ⟨_,(edge _ _).mpr (desc i _ (h.step i)).2.2⟩)
  obtain ⟨d,ad,v,l⟩ := rebuild names h sub no
  have check (i) := (vert (d i)).mp (v i)
  have line := linear H
  have eq : Eliminate.relation H = Tests V := funext fun j => funext fun x => funext fun y =>
    propext (names.ok j x y)
  rw [eq] at line
  refine ⟨d,ad,check,fun i j lt => ⟨check _,check _,?_⟩⟩
  refine strictThrough names h (R := fun i j => Tests V t (d j) (d i)) ?_
    (fun j => (edge _ _).mp (l j)) ?_ i j lt
  · intro k
    obtain ⟨_,rep⟩ := ad
    exact (rep.eval (n := id) (Γ := {nat}) (.inl rfl)).bind (olds H)
      (S := fun z => Graph.Entry (part V) r z.2 (OldInduction.old H (d k)))
      ((HullTriangle.entry_old_def (H := H) (z := fun _ => r) (x := Prod.snd)
        (y := fun _ => OldInduction.old H (d k)) (Term.const _) (Term.snd _ _) (Term.const _)))
      |>.congr fun _ => edge _ _
  intro a b c ab bc
  exact line.trans ⟨d c,(check _).1.1⟩ ⟨d b,(check _).1.1⟩ ⟨d a,(check _).1.1⟩ bc ab

end R5ZHZYCover.Screen
