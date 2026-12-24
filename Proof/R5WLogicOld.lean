import R5WDescentPath

/-! Head replacement gives actual numeral-indexed graphs for shifts and
for the decoded path of any single old real. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {r : Num V → Old V} {f : Num V → Num V}

theorem precomp (H : HeadData V) {u : Old V} (t : RowMatrix.Unary V u.val f)
    (p : Admissible H r) : Admissible H (r ∘ f) := by
  obtain ⟨g,w⟩ := p
  let a := bounded 9 6 (.and (Graph.entry 7 0 9) (Graph.entry 8 9 5))
  have m : Matrix false a := .bd _ _ (by decide) (.both (Pure.entry_matrix _ _ _)
    (Pure.entry_matrix _ _ _))
  have fr : ∀ j, a.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j l
    have := Pure.entry_slots 7 0 9 j
    have h := Pure.entry_slots 8 9 5 j
    simp only [a,bounded,free,bel,forall_const] at l
    grind
  let σ := update (update (fun _ : ℕ => NatPlus.wObj H) 7 u) 8 g
  let Q := fun i y => a.Real (part V) (fun _ => True)
    (update (update σ 0 i) 5 y) (fun _ _ => False)
  have read (n : Num V) (y : Old V) : Q (OldInduction.old H n) y ↔ r (f n) = y := by
    simp (disch := decide) only [Q,a,σ,bounded,bel,Real,Graph.entry_real,update_self,update_of_ne]
    constructor
    · rintro ⟨j,m,b,c⟩
      obtain ⟨k,rfl⟩ := NatPlus.numbers H j m
      obtain rfl : k = f n := (t n k).mp ((Image.entry_part H _ _ _).mp b)
      exact (w.2 _ _).mp c
    exact fun e => ⟨_,NatPlus.mem H (f n),(Image.entry_part H u (OldInduction.old H n)
      (OldInduction.old H (f n))).mpr ((t n _).mpr rfl),(w.2 _ _).mpr e⟩
  have fn (i) (mi : Mem (part V) i (NatPlus.wObj H)) : ∃ y, ∀ z, Q i z ↔ z = y := by
    obtain ⟨n,rfl⟩ := NatPlus.numbers H i mi
    exact ⟨_,fun z => (read n z).trans eq_comm⟩
  obtain ⟨v,dom,e⟩ := Image.graph H.model a m fr σ _ Q (fun _ _ => Iff.rfl) fn
  exact ⟨v,dom,fun n y => (e _ _).trans ((and_iff_right (NatPlus.mem H n)).trans (read n y))⟩

theorem binary_section {b : Num V → Num V → Num V} (p : PairGraph.Defines H b) (n : Num V) :
    ∃ u : Old V, RowMatrix.Unary V u.val (b n) := by
  let σ := update (fun _ : ℕ => NatPlus.wObj H) 7 (OldInduction.old H n)
  refine RowMatrix.unary H _ (p.form 6 7 0 5) (p.small _ _ _ _) ?_ σ (by simp [σ]) ?_
  · intro j l
    have := p.slots _ _ _ _ j l
    omega
  intro x y
  apply Iff.trans _ eq_comm
  exact p.spec _ _ _ _ _ n x y (by simp [σ,NatPlus.wObj]) (by simp [σ,OldInduction.old])
    (by simp [OldInduction.old]) (by simp [OldInduction.old])

/-- All old record sequences, with the actual arithmetic shifts. -/
theorem old_tails (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A) (mix : NatPlus.Mixed H A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∃ D : Tails (Num V) (Old V), D.admissible = Admissible H ∧
      D.shift = (PA.numbers A).plus := by
  letI := numOrder H
  letI := numBot (H := H) h
  let B := PA.numbers A
  have add : PairGraph.Defines H B.plus := ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
    fun w x y u σ => NatPlus.add_real H names.frame A h.zero h.succ mix (σ := σ) w x y u⟩
  have mono (n) : StrictMono (B.plus n) := by
    have d : Calc H {nat} (B.plus n) :=
      Eval.op add (Eval.constant H n) (Eval.number H (a := id) (.inl rfl))
    refine strictThrough names h (R := fun a b => B.plus n a < B.plus n b) ?_ ?_
      (fun _ _ _ => lt_trans)
    · exact fun a => Eval.num_lt (H := H) (Eval.constant H (B.plus n a)) d
    intro j
    rw [B.add_step]
    exact h.step _
  refine ⟨⟨Admissible H,B.plus,B.add_zero,mono,?_⟩,rfl,rfl⟩
  intro d adm n
  obtain ⟨_,w⟩ := binary_section add n
  exact precomp H w adm

/-- Local decoding for precisely one real. The old graph parameters for
both projections come from the named tests in the old structure. -/
theorem decode (names : BareRun.Named H) (b : Old V)
    (atF : ∀ i j, Descent.At (Tests V) (Reduct.read V b.val) i j ↔ f i = j) :
    ∃ u : Old V, RowMatrix.Unary V u.val f := by
  obtain ⟨l,hl⟩ := TestGraphs.graph H Raw.fstIndex (BareRun.formula _) (names.dom _) (names.ok _)
  obtain ⟨r,hr⟩ := TestGraphs.graph H Raw.sndIndex (BareRun.formula _) (names.dom _) (names.ok _)
  let a := bounded 10 6 (.and (bel 10 7) (.and (Graph.entry 8 10 0) (Graph.entry 9 10 5)))
  have m : Matrix false a := .bd _ _ (by decide) (.both (.mem _ _)
    (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))
  have fr : ∀ j, a.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j q
    have := Pure.entry_slots 8 10 0 j
    have h := Pure.entry_slots 9 10 5 j
    simp only [a,bounded,free,bel,forall_const] at q
    grind
  let σ := update (update (update (fun _ : ℕ => NatPlus.wObj H) 7 b) 8 l) 9 r
  refine RowMatrix.unary H _ a m fr σ (by simp [σ]) ?_
  intro x y
  rw [eq_comm,← atF]
  simp (disch := decide) only [a,σ,bounded,bel,Real,Graph.entry_real,update_self,update_of_ne]
  constructor
  · rintro ⟨z,m,bz,p,q⟩
    obtain ⟨j,rfl⟩ := NatPlus.numbers H z m
    exact ⟨j,bz,(hl _ _).mpr ((Image.entry_part H _ _ _).mp p),
      (hr _ _).mpr ((Image.entry_part H _ _ _).mp q)⟩
  rintro ⟨j,bj,p,q⟩
  exact ⟨_,NatPlus.mem H j,bj,(Image.entry_part H _ _ _).mpr ((hl _ _).mp p),
    (Image.entry_part H _ _ _).mpr ((hr _ _).mp q)⟩

theorem numeral_graph (H : HeadData V) : Admissible H (OldInduction.old H) := by
  obtain ⟨u,m,e⟩ := Image.graph H.model (.eq 0 5) (.eq 0 5)
    (by simp [free]) (fun _ => NatPlus.wObj H) (NatPlus.wObj H) Eq
    (by simp [Real]) (fun i _ => ⟨i,fun z => eq_comm⟩)
  exact ⟨u,m,fun n _ => (e _ _).trans (and_iff_right (NatPlus.mem H n))⟩

theorem path_old (names : BareRun.Named H) (T : Declared.Order) (b : Old V)
    (real : RealObj V b.val)
    (desc : Descent.Path (Tests V) (Descent.restrict (Tests V) T.dom T.rel) (Reduct.read V b.val))
    (lin : IsStrictTotalOrder {x // Descent.inside (Tests V) T.dom x}
      (fun x y => Tests V T.rel x.val y.val)) :
    letI := numOrder H
    ∃ f : Num V → Num V, Admissible H (OldInduction.old H ∘ f) ∧
      (∀ r : Num V → Old V, Admissible H r → Admissible H (r ∘ f)) ∧
      (∀ n y, Descent.At (Tests V) (Reduct.read V b.val) n y ↔ f n = y) ∧
      (∀ n, Descent.inside (Tests V) T.dom (f n)) ∧
      ∀ n m, n < m → Tests V T.rel (f m) (f n) := by
  letI := numOrder H
  obtain ⟨f,_,w,e⟩ := path names T ⟨_,real,rfl⟩ desc lin
  obtain ⟨_,a⟩ := decode names b w
  exact ⟨f,precomp H a (numeral_graph H),fun _ r => precomp H a r,w,e⟩

#print axioms precomp
#print axioms binary_section
#print axioms old_tails
#print axioms decode
#print axioms numeral_graph
#print axioms path_old
end R5WLogic
