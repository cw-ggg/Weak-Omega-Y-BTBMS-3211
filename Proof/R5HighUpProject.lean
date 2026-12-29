import R5HighUpOrder

/-! 缩域后的严格终词降列。取同一终词上最小的失败码，除去所有消歧步。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5HighUp
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Geo OmegaY.PTO.Gap
open R5WCode R5TriProbe
noncomputable section
variable {N : Type} {W : ℕ → N → N → Prop} {S : (N → Prop) → Prop}

def terminal (k n : ℕ) (W : ℕ → N → N → Prop) (x : N) :=
  ∃ i, Descent.inside W (restricted k n).dom i ∧ W (Raw.runIndex (decoderFor k).output) i x

def falls (k n : ℕ) (W : ℕ → N → N → Prop) (x y : N) :=
  terminal k n W x ∧ terminal k n W y ∧ W (indexOf (decoderFor k).compare.program) x y

theorem terminal_std (k n x : ℕ) : terminal k n standard x ↔
    ∃ a : BTBMS.Std, a.val ≤ A k (n+1) ∧ x = Encodable.encode (R4Validity.enc a.val) := by
  simp only [terminal,Raw.standard_run,(decoderFor k).graph.eval,Part.mem_some_iff,spec]
  constructor
  · rintro ⟨i,⟨a,l,e⟩,rfl⟩
    exact ⟨a,l,by rw [physical,word_eq e]⟩
  · rintro ⟨a,l,rfl⟩
    obtain ⟨i,e⟩ := covers k n a l
    exact ⟨i,⟨a,l,e⟩,by rw [physical,word_eq e]⟩

theorem falls_std (k n : ℕ) (x y : BTBMS.Std) :
    falls k n standard (Encodable.encode (R4Validity.enc x.val)) (Encodable.encode (R4Validity.enc y.val)) ↔
    x.val ≤ A k (n+1) ∧ y.val ≤ A k (n+1) ∧ x.val < y.val := by
  simp only [falls,terminal_std,(decoderFor k).compare.std,precedes,Denumerable.ofNat_encode,
    R4Validity.lt_iff,Encodable.encode_injective.eq_iff,R4Validity.enc_injective.eq_iff]
  constructor
  · rintro ⟨⟨a,h,e⟩,⟨b,t,f⟩,l⟩
    exact ⟨e.symm ▸ h,f.symm ▸ t,l⟩
  · rintro ⟨h,t,l⟩
    exact ⟨⟨x,h,rfl⟩,⟨y,t,rfl⟩,l⟩

/-- 依 R5WCode.Decoder.project 的最小失败码构造，保留真实缩域的来历。 -/
theorem project (k n : ℕ) [Nonempty N] (m : ModelOf paBase W S)
    (no : ¬∃ a, S a ∧ Descent.Path W (falls k n W) a) :
    Descent.OnDomain W S (restricted k n).dom (restricted k n).rel := by
  let D := decoderFor k
  intro p hp prog a ha
  by_contra fail
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨l,t,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hp)
  let bad := fun i => Descent.inside W (restricted k n).dom i ∧ ¬ p i ∧ i ≠ R.zero
  have smaller (i) (hi : Descent.inside W (restricted k n).dom i) (f : ¬p i) :
      ∃ j, bad j ∧ W (underlying k).rel j i := by
    by_contra h
    exact f (prog _ hi fun j hj e => by
      by_contra b
      exact h ⟨j,⟨hj,b,(((linked k).rel R _ _).mp e).1⟩,e⟩)
  have ha' : Ad R.M p := by rw [Ad,eq]; exact Definable.predicate W p
  have test : Ad R.M bad :=
    (R.relation (indexOf (test k n).program) R.M.idFn R.M.idFn).and (ha'.neg.and ((R.M.idFn.eq (R.M.K R.zero)).neg))
  let fiber := fun x i => bad i ∧ W (Raw.runIndex D.output) i x
  let active := fun x => ∃ i, fiber x i
  have ok : Bin R.M fiber := fun fx fi => (test.subst fi).and (R.relation _ fi fx)
  have seen : Ad R.M active := R.M.ex ok
  have vert {x} (h : active x) : terminal k n W x := by
    obtain ⟨i,⟨di,_,_⟩,gi⟩ := h
    exact ⟨i,di,gi⟩
  have live (x) (h : active x) : ∃ y, W (indexOf D.compare.program) y x ∧ active y := by
    obtain ⟨i,⟨⟨di,fi,ne⟩,gi⟩,least⟩ := R.M.least (p := fiber x) (ok (R.M.K x) R.M.idFn) h
    obtain ⟨j,b,e⟩ := smaller i di fi
    have eqx := (value_graph D R i x).mp gi
    have gj := (value_graph D R j _).mpr rfl
    refine ⟨_,?_,j,b,gj⟩
    rcases (((linked k).rel R j i).mp e).2.resolve_left ne with cmp|⟨w,lt⟩
    · exact eqx.symm ▸ cmp
    · exact (not_lt.mpr (least j ⟨b,(value_graph D R j _).mpr (eqx.trans w.symm)⟩) lt).elim
  obtain ⟨i,b,_⟩ := smaller a ha fail
  have init : active (value D R i) := ⟨_,b,(value_graph D R i _).mpr rfl⟩
  obtain ⟨g,hg,_,mem,edge⟩ := R.M.orbit seen
    (r := fun x y => W (indexOf D.compare.program) y x)
    (fun hx hy => R.relation _ hy hx) live init
  obtain ⟨A,hA,d⟩ := Descent.graph R hg (L := falls k n W)
    (fun j => ⟨vert (mem _),vert (mem _),edge j⟩)
  rw [Ad,eq] at hA
  exact no ⟨_,m.closed hp hA,d⟩

end
end R5HighUp
