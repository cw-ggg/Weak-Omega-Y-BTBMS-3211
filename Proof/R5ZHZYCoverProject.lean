import R5ZHZYCoverOrder
/-! 改写 R5WCodeStrict.project，保留输出上的附加检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZHZYCover.Screen
open R5WCode OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Geo OmegaY.PTO OmegaY.PTO.Gap Thin Reduct
variable (F : Screen) {N : Type} {W : ℕ → N → N → Prop} {S : (N → Prop) → Prop}

def vertex (W : ℕ → N → N → Prop) (x : N) := decoder.vertex W x ∧ F.pass W x

def lower (W : ℕ → N → N → Prop) (x y : N) :=
  F.vertex W x ∧ F.vertex W y ∧ W (indexOf decoder.compare.program) x y

theorem project [Nonempty N] (m : ModelOf paBase W S)
    (no : ¬∃ A, S A ∧ Descent.Path W (F.lower W) A) :
    Descent.OnDomain W S F.dom full.rel := by
  have L : decoder.Linked programs := decoder.link.choose_spec
  intro p hp prog a ha
  by_contra fail
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨l,t,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hp)
  let bad := fun i => Descent.inside W F.dom i ∧ ¬ p i ∧ i ≠ R.zero
  have smaller (i) (hi : Descent.inside W F.dom i) (f : ¬p i) :
      ∃ j, bad j ∧ W full.rel j i := by
    by_contra h
    exact f (prog _ hi fun j hj e => by
      by_contra b
      exact h ⟨j,⟨hj,b,((L.rel R _ _).mp e).1⟩,e⟩)
  have ha' : Ad R.M p := by rw [Ad,eq]; exact Definable.predicate W p
  have test : Ad R.M bad :=
    (R.relation _ R.M.idFn R.M.idFn).and (ha'.neg.and ((R.M.idFn.eq (R.M.K R.zero)).neg))
  let fiber := fun x i => bad i ∧ W (Raw.runIndex decoder.output) i x
  let active := fun x => ∃ i, fiber x i
  have ok : Bin R.M fiber := fun fx fi => (test.subst fi).and (R.relation _ fi fx)
  have seen : Ad R.M active := R.M.ex ok
  have vert {x} (h : active x) : F.vertex W x := by
    obtain ⟨i,⟨di,_,ne⟩,gi⟩ := h
    obtain ⟨_,di,test⟩ := (F.inside R i).mp di
    obtain ⟨history,cert⟩ := (L.dom R i).mp ((guardTest.inside R i).mp di).1
    refine ⟨?_,by rw [(value_graph decoder R i x).mp gi]; exact test⟩
    refine ⟨?_,i,mt (R.zero_graph _ _).mp ne, history,gi⟩
    rw [(value_graph decoder R i x).mp gi]; exact cert.resolve_left ne
  have live (x) (h : active x) : ∃ y, W (indexOf decoder.compare.program) y x ∧ active y := by
    obtain ⟨i,⟨⟨di,fi,ne⟩,gi⟩,least⟩ := R.M.least (p := fiber x) (ok (R.M.K x) R.M.idFn) h
    obtain ⟨j,b,e⟩ := smaller i di fi
    have eqx := (value_graph decoder R i x).mp gi
    have gj := (value_graph decoder R j _).mpr rfl
    refine ⟨_,?_,j,b,gj⟩
    rcases ((L.rel R j i).mp e).2.resolve_left ne with cmp|⟨w,lt⟩
    · exact eqx.symm ▸ cmp
    · exact (not_lt.mpr (least j ⟨b,(value_graph decoder R j _).mpr (eqx.trans w.symm)⟩) lt).elim
  obtain ⟨i,b,_⟩ := smaller a ha fail
  have init : active (value decoder R i) := ⟨_,b,(value_graph decoder R i _).mpr rfl⟩
  obtain ⟨g,hg,_,mem,edge⟩ := R.M.orbit seen
    (r := fun x y => W (indexOf decoder.compare.program) y x)
    (fun hx hy => R.relation _ hy hx) live init
  obtain ⟨A,hA,d⟩ := Descent.graph R hg (L := F.lower W)
    (fun j => ⟨vert (mem _),vert (mem _),edge j⟩)
  rw [Ad,eq] at hA
  exact no ⟨_,m.closed hp hA,d⟩

end R5ZHZYCover.Screen
