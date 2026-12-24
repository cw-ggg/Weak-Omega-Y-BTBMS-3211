import R5WCodeProject

/-! Eliminate repeated histories by taking the least failing code in each
fiber. One internal orbit then gives a single real of strictly falling words. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5WCode.Decoder
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Geo OmegaY.PTO OmegaY.PTO.Gap Thin Reduct
variable {n k : Nat} {N : Type} {W : Nat → N → N → Prop} {S : (N → Prop) → Prop}
variable (D : Decoder n)

/-- The vertex of the projected graph is the word, not the certifying history. -/
def vertex (W : Nat → N → N → Prop) (x : N) :=
  W (indexOf D.audit.program) x x ∧ ∃ i, ¬ W Raw.zeroIndex i i ∧
    W (indexOf D.history.program) i i ∧ W (Raw.runIndex D.output) i x

def lower (W : Nat → N → N → Prop) (x y : N) :=
  D.vertex W x ∧ D.vertex W y ∧ W (indexOf D.compare.program) x y

theorem vertex_std (x : Nat) : D.vertex standard x ↔
    Relation.TransGen TBMSY.BTBMS.NER.Raw.Step (Denumerable.ofNat TBMS.Native.Expr x) (WeakE.Fn n) := by
  simp only [vertex,D.audit.std,D.history.std,Raw.standard_run,D.graph.eval,Part.mem_some_iff,
    RawModel.standardModel.zero_graph]
  constructor
  · rintro ⟨_,i,hi,ci,rfl⟩
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ci
    rw [physical,Denumerable.ofNat_encode,word_eq hy]
    exact (positive_iff.mp ⟨i,Nat.pos_of_ne_zero hi,hy⟩).1
  · intro h
    obtain ⟨w,ok⟩ := total_check n _ h
    obtain ⟨i,hi,e⟩ := positive_iff.mpr ⟨h,w,ok⟩
    simp only [check,Bool.and_eq_true] at ok
    exact ⟨ok.2,i,Nat.ne_of_gt hi,Option.isSome_iff_exists.mpr ⟨_,e⟩,
      by rw [physical,word_eq e,Denumerable.encode_ofNat]⟩

def SafeWords (k : Nat) := ∀ {U : Type} (V : Nat → U → U → Prop) (M : Thin.Model true k V),
  let W := Eliminate.relation M.toHeadData
  ¬ ∃ A, Reals V A ∧ Descent.Path W (D.lower W) A

variable {D} {P : Programs n (check n)}

/-- A Henkin set failing induction supplies an admitted path of strict
word comparisons, even if the natural numbers are externally ill-founded. -/
theorem project (L : D.Linked P) [Nonempty N] (m : ModelOf paBase W S)
    (no : ¬∃ A, S A ∧ Descent.Path W (D.lower W) A) :
    Descent.OnDomain W S P.dom P.rel := by
  intro p hp prog a ha
  by_contra fail
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨l,t,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hp)
  let bad := fun i => Descent.inside W P.dom i ∧ ¬ p i ∧ i ≠ R.zero
  have smaller (i) (hi : Descent.inside W P.dom i) (f : ¬p i) :
      ∃ j, bad j ∧ W P.rel j i := by
    by_contra h
    exact f (prog _ hi fun j hj e => by
      by_contra b
      exact h ⟨j,⟨hj,b,((L.rel R _ _).mp e).1⟩,e⟩)
  have ha' : Ad R.M p := by rw [Ad,eq]; exact Definable.predicate W p
  have test : Ad R.M bad :=
    (R.relation _ R.M.idFn R.M.idFn).and (ha'.neg.and ((R.M.idFn.eq (R.M.K R.zero)).neg))
  let fiber := fun x i => bad i ∧ W (Raw.runIndex D.output) i x
  let active := fun x => ∃ i, fiber x i
  have ok : Bin R.M fiber := fun fx fi => (test.subst fi).and (R.relation _ fi fx)
  have seen : Ad R.M active := R.M.ex ok
  have vert {x} (h : active x) : D.vertex W x := by
    obtain ⟨i,⟨di,_,ne⟩,gi⟩ := h
    obtain ⟨history,cert⟩ := (L.dom R i).mp di
    refine ⟨?_,i,mt (R.zero_graph _ _).mp ne, history,gi⟩
    rw [(value_graph D R i x).mp gi]; exact cert.resolve_left ne
  have live (x) (h : active x) : ∃ y, W (indexOf D.compare.program) y x ∧ active y := by
    obtain ⟨i,⟨⟨di,fi,ne⟩,gi⟩,least⟩ := R.M.least (p := fiber x) (ok (R.M.K x) R.M.idFn) h
    obtain ⟨j,b,e⟩ := smaller i di fi
    have eqx := (value_graph D R i x).mp gi
    have gj := (value_graph D R j _).mpr rfl
    refine ⟨_,?_,j,b,gj⟩
    rcases ((L.rel R j i).mp e).2.resolve_left ne with cmp|⟨w,lt⟩
    · exact eqx.symm ▸ cmp
    · exact (not_lt.mpr (least j ⟨b,(value_graph D R j _).mpr (eqx.trans w.symm)⟩) lt).elim
  obtain ⟨i,b,_⟩ := smaller a ha fail
  have init : active (value D R i) := ⟨_,b,(value_graph D R i _).mpr rfl⟩
  obtain ⟨g,hg,_,mem,edge⟩ := R.M.orbit seen
    (r := fun x y => W (indexOf D.compare.program) y x)
    (fun hx hy => R.relation _ hy hx) live init
  obtain ⟨A,hA,d⟩ := Descent.graph R hg (L := D.lower W)
    (fun j => ⟨vert (mem _),vert (mem _),edge j⟩)
  rw [Ad,eq] at hA
  exact no ⟨_,m.closed hp hA,d⟩

theorem safe (L : D.Linked P) (h : D.SafeWords k) : P.Safe k := by
  intro U V M
  letI : Nonempty (Num V) := ⟨(BareNumbers.numbers M.toHeadData).zero⟩
  exact (onDomain_iff M).mp (project L (Bare.Reglue.arithmetic M.toHeadData) (h V M))

theorem certificate (D : Decoder n) (h : D.SafeWords (n+1)) : Nonempty (R4Reverse.Certificate n) := by
  obtain ⟨P,L⟩ := D.link
  obtain ⟨g⟩ := P.protect
  exact ⟨Guarded.certificate ⟨P,g⟩ (P.safe_guard g (safe L h))⟩

end R5WCode.Decoder
