import R5WInternalOld

/-! The reading programs have old graphs. A single old graph also supplies
least nonzero histories for the entire replacement word sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WInternal
open R5WCode OneY.PairPTO.ACA Second Formula OmegaY.PTO.Gap Thin Reduct R5WDescent R5WRead
open Function _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {d : Num V → Num V}

theorem run_graph (names : BareRun.Named H) {f : Raw.Func} (h : Raw.PR f) : NumGraph V (f R) := by
  obtain ⟨c,_,run⟩ := h
  obtain ⟨g,eq⟩ := TestGraphs.graph H (Raw.runIndex c) (BareRun.formula _) (names.dom _) (names.ok _)
  exact ⟨g,fun x y => (eq _ _).symm.trans ((R.graph _ x y).trans (R.run_iff (run R x)))⟩

theorem project_old (names : BareRun.Named H) {f : Raw.Func} (h : Raw.PR f)
    (old : Admissible H (OldInduction.old H ∘ d)) :
    Admissible H (OldInduction.old H ∘ f R ∘ d) := by
  obtain ⟨g,rep⟩ := old
  have read : RowMatrix.Unary V g.val d := fun x y =>
    (Image.entry_part H g (OldInduction.old H x) (OldInduction.old H y)).symm.trans
      ((rep.2 _ _).trans ((OldInduction.old_inj H).eq_iff.trans eq_comm))
  obtain ⟨_,u⟩ := run_graph R names h
  exact R5WLogic.precomp H (r := OldInduction.old H ∘ f R) (f := d) read (R5WLogic.precomp H u (R5WLogic.numeral_graph H))

theorem arrays_old (names : BareRun.Named H) (old : Admissible H (OldInduction.old H ∘ d)) :
    Admissible H (OldInduction.old H ∘ len R ∘ d) ∧
    NumGraph V (fun z => get R (R.left z) (R.right z)) :=
  ⟨project_old R names (len_pr Raw.PR.id) old,
   run_graph R names (get_pr Raw.PR.id.left Raw.PR.id.right)⟩

def Witness (D : Decoder m) (d : Num V → Num V) (i j : Num V) :=
  j ≠ R.zero ∧ Tests V (indexOf D.history.program) j j ∧ value D R j = d i

theorem witness_test (D : Decoder m) (names : BareRun.Named H)
    (old : Admissible H (OldInduction.old H ∘ d)) : Nonempty (Test H (Witness R D d)) := by
  obtain ⟨g,rep⟩ := old
  let a := Raw.zeroIndex
  let b := indexOf D.history.program
  let c := Raw.runIndex D.output
  let f := BareRun.formula
  let q := Formula.and (.neg ((f a).form 6 5 5)) (.and ((f b).form 6 5 5)
    (bounded 8 6 (.and (Graph.entry 7 0 8) ((f c).form 6 5 8))))
  have mat : Matrix false q := .both (.neg ((f a).small _ _ _)) (.both ((f b).small _ _ _)
    (.bd _ _ (by decide) (.both (Pure.entry_matrix _ _ _) ((f c).small _ _ _))))
  have fr (i) (h : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have ea := (f a).slots 6 5 5 i
    have eb := (f b).slots 6 5 5 i
    have ec := (f c).slots 6 5 8 i
    have eg := Pure.entry_slots 7 0 8 i
    simp only [q,bounded,bel,free] at h
    grind
  refine ⟨q,mat,fr,update (fun _ => NatPlus.wObj H) 7 g,by simp,?_⟩
  intro σ h i j ei ej
  have w : σ 6 = NatPlus.wObj H := by simpa using h 6 (by decide)
  have t : σ 7 = g := by simpa using h 7 (by decide)
  simp (disch := decide) only [q,Real,bounded,bel,(f a).read,(f b).read,(f c).read,
    Graph.entry_real,update_self,update_of_ne,w,t,ei,ej]
  rw [names.ok a j j,names.ok b j j,R.zero_graph]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨y,_,e,v⟩
    rw [← (rep.2 i y).mp e] at v
    exact ((value_graph D R _ _).mp ((names.ok c j _).mp v)).symm
  exact fun e => ⟨_,NatPlus.mem H (d i),(rep.2 i _).mpr rfl,
    (names.ok c j _).mpr ((value_graph D R _ _).mpr e.symm)⟩

theorem histories_old (names : BareRun.Named H)
    (old : Admissible H (OldInduction.old H ∘ d)) (v : ∀ i, Marked R D (d i)) :
    ∃ h : Num V → Num V, Admissible H (OldInduction.old H ∘ h) ∧
      ∀ i, Witness R D d i (h i) ∧ ∀ j < h i, ¬ Witness R D d i j := by
  obtain ⟨test⟩ := witness_test R D names old
  obtain ⟨h,⟨_,g⟩,ok⟩ := test.seek (fun i => (v i).2.2)
  refine ⟨h,R5WLogic.precomp H g (R5WLogic.numeral_graph H),fun i => ⟨(ok i).1,?_⟩⟩
  intro j hj
  apply (ok i).2 j
  apply (num_lt names j (h i)).mp
  rw [R.less]
  exact hj
end
end R5WInternal

#check R5WInternal.Certified.vertex
#check R5WInternal.Certified.edge
#check R5WInternal.histories_old
#check R5WInternal.layer_iff
#check R5WInternal.iso_cofinal
