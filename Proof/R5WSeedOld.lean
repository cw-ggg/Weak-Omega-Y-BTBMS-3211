import R5WCodeReview
import R5WReadGraph

/-! A replacement old path. The initial real can be at any level. -/
set_option autoImplicit false
namespace R5WSeed
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HeadClock R4Forest R5WDescent R5WCode R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  {n k : ℕ} {D : Decoder n}

/-- The old domain includes exactly the audited words with an actual nonzero
history. No semantic interpretation of nonstandard words is used here. -/
theorem vertices (D : Decoder n) (names : BareRun.Named H) :
    ∃ s : Old V, (∀ x, Mem (part V) x s → Mem (part V) x (NatPlus.wObj H)) ∧
      ∀ i, Mem (part V) (OldInduction.old H i) s ↔ D.vertex (Tests V) i := by
  let a := indexOf D.audit.program
  let b := Raw.zeroIndex
  let c := indexOf D.history.program
  let d := Raw.runIndex D.output
  let f := BareRun.formula
  let q := Formula.and ((f a).form 1 0 0) (bounded 5 1 (.and (.neg ((f b).form 1 5 5))
    (.and ((f c).form 1 5 5) ((f d).form 1 5 0))))
  have m : Matrix false q := .both ((f a).small _ _ _) (.bd _ _ (by decide)
    (.both (.neg ((f b).small _ _ _)) (.both ((f c).small _ _ _) ((f d).small _ _ _))))
  have fr : ¬q.free false 2 := by
    have h1 := (f a).slots 1 0 0 2
    have h2 := (f b).slots 1 5 5 2
    have h3 := (f c).slots 1 5 5 2
    have h4 := (f d).slots 1 5 0 2
    simp only [q,bounded,bel,free]
    grind
  obtain ⟨s,hs⟩ := H.model.separate q m fr (fun _ => NatPlus.wObj H) (fun _ _ => False)
  refine ⟨s,fun x l => ((hs x).mp l).1,fun i => ?_⟩
  rw [hs,and_iff_right (NatPlus.mem H i)]
  simp (disch := decide) only [q,bounded,bel,Real,(f a).read,(f b).read,(f c).read,(f d).read,
    update_self,update_of_ne]
  refine and_congr (names.ok a i i) ?_
  constructor
  · rintro ⟨x,l,w,y,z⟩
    obtain ⟨j,rfl⟩ := NatPlus.numbers H _ l
    exact ⟨j,mt (names.ok b j j).mpr w,(names.ok c j j).mp y,(names.ok d j i).mp z⟩
  rintro ⟨j,w,y,z⟩
  exact ⟨_,NatPlus.mem H j,mt (names.ok b j j).mp w,(names.ok c j j).mpr y,(names.ok d j i).mpr z⟩

/-- The set of rank values separated here need not be old. -/
theorem refute_min (H : HeadData V) {s r : Old V} {f : Num V → Num V}
    (w : Calc H {nat} f) (inside : ∀ i, Mem (part V) (OldInduction.old H (f i)) s)
    (step : ∀ i, ∃ j, Graph.Entry (part V) r (OldInduction.old H (f j)) (OldInduction.old H (f i))) :
    ¬ SetRank.Min (part V) s r := by
  intro wf
  obtain ⟨g,_,total,down⟩ := SetRank.collapse H.model wf
  have t : Term {old} (old (V := V)) := .inl rfl
  have q : Def V {old (V := V)} (fun y => ∃ i, Graph.Entry V g.val (f i).val y.val) := by
    refine Def.ex (S := fun z : Old V × Num V => Graph.Entry V g.val (f z.2).val z.1.val) ?_ (numbers H)
    have wf' : Calc H (up {old (V := V)} nat) (fun z => f z.2) := by
      apply Def.comp w (fun z : (Old V × Num V) × Num V => (z.1.2,z.2))
      rintro _ (rfl|⟨⟨i,hi⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : i = nat := hi
      exact (Term.snd _ _).fst _
    exact Eval.useNum (H := H) wf' (S := fun z => Graph.Entry V g.val z.2.val z.1.1.val)
      (Def.entry (Term.const _) (Term.snd _ _) ((t.fst nat).fst nat))
  obtain ⟨x,sub,p⟩ := q.separate H H.carrier fun y => (H.old _).mp y.property
  have hit (y : Old V) : Mem V y.val x ↔ ∃ i, Graph.Entry (part V) g (OldInduction.old H (f i)) y :=
    (p y).trans (exists_congr fun i => (Image.entry_part H g (OldInduction.old H (f i)) y).symm)
  obtain ⟨y,_,hy⟩ := total _ (inside (BareNumbers.numbers H).zero)
  obtain ⟨z,m,least⟩ := regular H x ⟨y.val,(hit y).mpr ⟨_,hy⟩⟩
  let v : Old V := ⟨z,(H.old _).mpr (sub _ m)⟩
  obtain ⟨i,e⟩ := (hit v).mp m
  obtain ⟨j,l⟩ := step i
  obtain ⟨u,_,hu⟩ := total _ (inside j)
  exact least _ ((down _ _ e u).mpr ⟨_,inside j,l,hu⟩) ((hit u).mpr ⟨j,hu⟩)

/-- Outside the chosen set the transition just enters it. -/
theorem jump_test (H : HeadData V) (s r : Old V) : Nonempty (Test H (fun i j =>
    Mem (part V) (OldInduction.old H j) s ∧ (Mem (part V) (OldInduction.old H i) s →
    Graph.Entry (part V) r (OldInduction.old H j) (OldInduction.old H i)))) := by
  let q := Formula.and (bel 5 7) (.imp (bel 0 7) (Graph.entry 8 5 0))
  have m : Matrix false q := .both (.mem _ _) (Val.imp_matrix (.mem _ _) (Pure.entry_matrix _ _ _))
  have fr (i) (a : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have := Pure.entry_slots 8 5 0 i
    simp only [q,Formula.imp,bel,free] at a
    grind
  refine ⟨q,m,fr,update (update (fun _ => NatPlus.wObj H) 7 s) 8 r,by simp,?_⟩
  intro σ h i j a b
  have u : σ 7 = s := by simpa using h 7 (by decide)
  have v : σ 8 = r := by simpa using h 8 (by decide)
  simp only [q,real_imp,Real,bel,Mem,Graph.entry_real,u,v,a,b]

/-- Discard the initial zero, which need not be a word. -/
theorem rebuild (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    {s r : Old V} (sub : ∀ x, Mem (part V) x s → Mem (part V) x (NatPlus.wObj H))
    (fail : ¬SetRank.Min (part V) s r) :
    ∃ d, Admissible H (OldInduction.old H ∘ d) ∧ (∀ i, Mem (part V) (OldInduction.old H (d i)) s) ∧
      ∀ i, Graph.Entry (part V) r (OldInduction.old H (d (A.S i))) (OldInduction.old H (d i)) := by
  letI := numOrder H
  unfold SetRank.Min at fail
  push Not at fail
  obtain ⟨t,inc,⟨x,m⟩,below⟩ := fail
  obtain ⟨T⟩ := jump_test H t r
  obtain ⟨p,⟨u,q⟩,e⟩ := T.seek (by
    intro i
    by_cases a : Mem (part V) (OldInduction.old H i) t
    · obtain ⟨z,k,l⟩ := below _ a
      obtain ⟨j,rfl⟩ := NatPlus.numbers H _ (sub _ (inc _ k))
      exact ⟨j,k,fun _ => l⟩
    obtain ⟨j,rfl⟩ := NatPlus.numbers H _ (sub _ (inc _ m))
    exact ⟨j,m,fun w => (a w).elim⟩)
  obtain ⟨b,⟨v,g⟩,_,next⟩ := iterateGraph names h (f := p) ⟨u,q⟩
  refine ⟨p ∘ b,R5WLogic.precomp H (r := OldInduction.old H ∘ p) (f := b) g
    (R5WLogic.precomp H q (R5WLogic.numeral_graph H)),
    fun i => inc _ (e _).1.1,fun i => ?_⟩
  simp only [comp_apply,next]
  exact (e _).1.2 (e _).1.1

/-- Existence is preserved. The rebuilt sequence need not agree with any
specified term of the input sequence. -/
theorem old_words (lin : D.Linear) (names : BareRun.Named H)
    {f : Num V → Num V} (w : Calc H {nat} f) (inside : ∀ i, D.vertex (Tests V) (f i))
    (desc : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (f j) (f i)) :
    letI := numOrder H
    ∃ d : Num V → Num V, Admissible H (OldInduction.old H ∘ d) ∧
      (∀ i, D.vertex (Tests V) (d i)) ∧ ∀ i j, i < j → D.lower (Tests V) (d j) (d i) := by
  letI := numOrder H
  obtain ⟨A,h,_⟩ := names.arithmetic
  obtain ⟨s,sub,vert⟩ := vertices D names
  let t := indexOf D.compare.program
  obtain ⟨r,rel⟩ := TestGraphs.relation H.model (BareRun.formula t) (NatPlus.wObj H)
  have edge (i j) : Graph.Entry (part V) r (OldInduction.old H i) (OldInduction.old H j) ↔
      Tests V t i j := by
    rw [rel,and_iff_right (NatPlus.mem H i),and_iff_right (NatPlus.mem H j)]
    exact names.ok _ _ _
  have no := refute_min H (s := s) (r := r) w (fun i => (vert _).mpr (inside i))
    (fun i => ⟨_,(edge _ _).mpr (desc i _ (h.step i)).2.2⟩)
  obtain ⟨d,ad,v,l⟩ := rebuild names h sub no
  have check (i) := (vert (d i)).mp (v i)
  have line := lin H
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
  exact line.trans ⟨d c,(check _).1⟩ ⟨d b,(check _).1⟩ ⟨d a,(check _).1⟩ bc ab

/-- Recoding a single old numerical graph as an arithmetic real. -/
theorem encode (names : BareRun.Named H) {d : Num V → Num V}
    (ad : Admissible H (OldInduction.old H ∘ d)) :
    ∃ B, Reals V B ∧ ∀ i y, Descent.At (Tests V) B i y ↔ d i = y := by
  obtain ⟨A,_⟩ := names.arithmetic
  obtain ⟨g,rep⟩ := ad
  let P := fun z => d (A.left z) = A.right z
  have t : Term {nat} (nat (V := V)) := .inl rfl
  have l : Calc H {nat} A.left :=
    (test_def names Raw.fstIndex (a := Prod.fst) (b := Prod.snd) (t.fst nat) (Term.snd _ _)).congr
      fun _ => (A.fst_graph _ _).trans eq_comm
  have r : Calc H {nat} A.right :=
    (test_def names Raw.sndIndex (a := Prod.fst) (b := Prod.snd) (t.fst nat) (Term.snd _ _)).congr
      fun _ => (A.snd_graph _ _).trans eq_comm
  have p : Def V {nat} P := by
    refine Eval.useNum (H := H) l (S := fun z => d z.2 = A.right z.1) ?_
    refine Eval.useNum (H := H) (r.fst nat) (S := fun z => d z.1.2 = z.2) ?_
    exact (Def.entry (Term.const g.val) ((Term.snd _ _).fst nat) (Term.snd _ _)).congr fun z =>
      (Image.entry_part H g (OldInduction.old H z.1.2) (OldInduction.old H z.2)).symm.trans
        ((rep.2 _ _).trans (OldInduction.old_inj H).eq_iff)
  refine ⟨P,p.reals H,fun i y => ?_⟩
  constructor
  · rintro ⟨z,e,a,b⟩
    rw [(A.fst_graph _ _).mp a,(A.snd_graph _ _).mp b]
    exact e
  rintro rfl
  exact ⟨A.pair i (d i),by simp [P,A.left_pair,A.right_pair],
    (A.fst_graph _ _).mpr (A.left_pair _ _).symm,(A.snd_graph _ _).mpr (A.right_pair _ _).symm⟩

theorem safe_iff_old (lin : D.Linear) : D.SafeWords k ↔
    ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true k V), BareRun.Named M.toHeadData →
      letI := numOrder M.toHeadData
      ¬ ∃ d : Num V → Num V, Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d) ∧
        (∀ i, D.vertex (Tests V) (d i)) ∧ ∀ i j, i < j → D.lower (Tests V) (d j) (d i) := by
  constructor
  · intro safe U V M names
    letI := numOrder M.toHeadData
    rintro ⟨d,ad,_,l⟩
    obtain ⟨B,real,r⟩ := encode names ad
    obtain ⟨A,h,_⟩ := names.arithmetic
    have eq : Eliminate.relation M.toHeadData = Tests V := funext fun j => funext fun x =>
      funext fun y => propext (names.ok j x y)
    have no := safe V M
    dsimp only at no
    rw [eq] at no
    exact no ⟨B,real,fun i => ⟨d i,(r i _).mpr rfl,fun y => (r i y).mp,A.S i,d (A.S i),
      (A.succ_graph _ _).mpr rfl,(r _ _).mpr rfl,l i _ (h.step i)⟩⟩
  intro stop
  apply (R5WCodeReview.safe_iff lin).mpr
  intro U V M N names
  letI := numOrder N.toHeadData
  rintro W ⟨_,f,_,w,_,v,d⟩
  exact stop _ N names (old_words lin names (f := f) w v d)

#print axioms vertices
#print axioms old_words
#print axioms safe_iff_old
end R5WSeed
