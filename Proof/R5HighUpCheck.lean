import R5HighUpTables

/-! 外部核验的有限词测试在旧自然数中的使用。 -/
set_option autoImplicit false
namespace R5HighUp
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct RankTransfer R5TriProbe R5WCode
noncomputable section
variable {K r p : ℕ} {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K r p N R O} {S : Signature K r p}

def checked (k n t : ℕ) := ∀ x : BTBMS.Std, x.val ≤ A k (n+1) →
  let a := Encodable.encode (R4Validity.enc x.val)
  standard t a a

def testFormula (k n t : ℕ) : Formula :=
  Formula.imp (.and (Descent.domain (restricted k n).dom 0)
    (.rel (Raw.runIndex (decoderFor k).output) 0 1)) (.rel t 1 1)

theorem testTruth {k n t : ℕ} (h : checked k n t) : numberTruth (testFormula k n t) := by
  have fo : (testFormula k n t).firstOrder := by
    have f (d : Option ℕ) : (Descent.domain d 0).firstOrder := by cases d <;> trivial
    simp only [testFormula,Formula.imp,Formula.firstOrder,f,and_self]
  refine ⟨fo,fun ρ => ?_⟩
  apply (Formula.forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
  rw [testFormula,Formula.real_imp,Formula.Real,Formula.Real,Descent.domain_real]
  rintro ⟨d,e⟩
  obtain ⟨x,l,a⟩ := (terminal_std k n (ρ 1)).mp ⟨ρ 0,d,e⟩
  rw [a]
  exact h x l

omit [Nonempty N] in
theorem transferTest (g : Good C S) {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    (P : Placement H C.test C.sets) {k n t : ℕ} (h : checked k n t) (x : Num V)
    (e : terminal k n (Eliminate.relation H) x) : Eliminate.relation H t x x := by
  obtain ⟨i,a,b⟩ := e
  obtain ⟨u,rfl⟩ := P.e.surjective i
  obtain ⟨v,rfl⟩ := P.e.surjective x
  let σ : Val N R O := ⟨Function.update (fun _ => u) 1 v,
    fun _ => Classical.arbitrary R,fun _ => Classical.arbitrary O⟩
  have k' := (C.numbers g.n _ σ).mp (g.truth _ (testTruth h) σ)
  rw [testFormula,Formula.real_imp,Formula.Real,Formula.Real,Descent.domain_real] at k'
  simp only [Formula.Real,σ,Function.update_self,Function.update_of_ne (by decide : (0:ℕ) ≠ 1)] at k'
  exact (P.agree _ _ _).mpr (k' ⟨(P.agree_dom _ _).mp a,(P.agree _ _ _).mp b⟩)

/-- 实例。所有缩域终词都是 F[k] 的真后代，因此满足原解码器的审计。 -/
theorem audit_checked (k n : ℕ) : checked k n (indexOf (decoderFor k).audit.program) := by
  intro x l
  obtain ⟨i,e⟩ := covers k n x l
  have step : Relation.TransGen TBMSY.BTBMS.NER.Raw.Step (R4Validity.enc x.val) (WeakE.Fn k) := by
    rcases R5WCode.source e with ⟨_,eq⟩|s
    · have a : x.val = (R5WEqualityWindow.term k).val := R4Validity.enc_injective
        (eq.trans (R4Validity.read_eq (WeakE.layer k)).symm)
      exact (a.not_lt (l.trans_lt ((children k n).2.trans (R5TriProbe.upper k)))).elim
    exact s
  exact ((decoderFor k).vertex_std _ |>.mpr (by rw [Denumerable.ofNat_encode]; exact step)).1

/-- 任意内部下标的实际旧图读值都通过外部已核验的数值程序。 -/
theorem graph_test {n t : ℕ} {P : R5HighAux.Old.Tables K (n+6)}
    {B : Frame K (n+7) 2 N R O} {D : SetTree.Arithmetic B.test B.sets}
    (g : Good B (R5HighAux.Old.signature P)) {z : HeadClock.OldDef.Obj (baseOf g D)}
    (d : oldGraph (baseOf g D) (K+1) n z) (h : checked (K+1) n t) :
    let H := (baseOf g D).H
    let W := Eliminate.relation H
    ∀ i x, Descent.At W (fun j => Mem (part (baseOf g D).V) (OldInduction.old H j) z) i x → W t x x := by
  intro H W i x e
  obtain ⟨u,_,uniq,_,_,_,_,l⟩ := d.2 i
  obtain rfl := uniq x e
  exact transferTest g (((oldClass g D).inside g).placement g) h _ l.2.1

end
end R5HighUp
