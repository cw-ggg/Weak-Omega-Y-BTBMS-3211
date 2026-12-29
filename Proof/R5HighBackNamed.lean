import R5HighBackExact
import R5HighUpNamed
import R5HighFuseHead

/-! 有名的同一旧部，实际副本和程序的完整验史条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighBack
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct RankTransfer HeadClock.OldDef SetTree.Build.Relative R5HighUp
open R5HighAux.Old (Tables signature Solves result solution)
variable {K r p n : ℕ} {N R O U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {C : Frame K r p N R O} {S : Signature K r p}

/-- 缩域排除了空历史，并且保留原解码器的验史程序。 -/
noncomputable def historyFormula (k n : ℕ) : Formula :=
  .imp (Descent.domain (restricted k n).dom 0)
    (.and (.neg (.rel Raw.zeroIndex 0 0)) (.rel (indexOf (decoderFor k).history.program) 0 0))

theorem history_truth (k n : ℕ) : numberTruth (historyFormula k n) := by
  have fo : (historyFormula k n).firstOrder := by
    have f (d : Option ℕ) : (Descent.domain d 0).firstOrder := by cases d <;> trivial
    simp only [historyFormula,Formula.imp,Formula.firstOrder,f,and_self]
  refine ⟨fo,fun ρ => ?_⟩
  apply (Formula.forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
  rw [historyFormula,Formula.real_imp,Descent.domain_real]
  intro a
  simp only [Formula.Real,RawModel.standardModel.zero_graph,(decoderFor k).history.std]
  refine ⟨?_,((history k).inside _).mp (subset k n _ a)⟩
  obtain ⟨x,l,e⟩ := (spec k n _).mp a
  intro eq
  rw [eq] at e
  have same : x.val = (R5WEqualityWindow.term k).val := R4Validity.enc_injective
    ((Option.some.inj e).symm.trans (R4Validity.read_eq (WeakE.layer k)).symm)
  exact same.not_lt (l.trans_lt ((R5TriProbe.children k n).2.trans (R5TriProbe.upper k)))

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]

omit [Nonempty N] in
theorem vertex (g : Good C S) (P : Placement H C.test C.sets) (k n : ℕ) (x : Num V)
    (a : terminal k n (Eliminate.relation H) x) : (decoderFor k).vertex (Eliminate.relation H) x := by
  refine ⟨transferTest g P (audit_checked k n) x a,?_⟩
  obtain ⟨i,di,read⟩ := a
  obtain ⟨j,rfl⟩ := P.e.surjective i
  let v : Val N R O := ⟨fun _ => j,fun _ => Classical.arbitrary R,fun _ => Classical.arbitrary O⟩
  have h := (C.numbers g.n _ v).mp (g.truth _ (history_truth k n) v)
  rw [historyFormula,Formula.real_imp,Descent.domain_real] at h
  have b := h ((P.agree_dom _ _).mp di)
  exact ⟨_,mt (P.agree _ _ _).mp b.1,(P.agree _ _ _).mpr b.2,read⟩

variable {P : Tables K (n+6)} {B : Frame K (n+7) 2 N R O} {A : SetTree.Arithmetic B.test B.sets}

/-- 取 `execution` 给的同一 `z`，在有名的旧部重读各行。 -/
theorem namedExecution (g : Good B (signature P)) (h : Tall A) {z : Obj (baseOf g A)}
    (path : oldGraph (baseOf g A) (K+1) n z) :
    let E := R5HighUp.namedBase (baseOf g A)
    R5HighFuse.Base E.H ∧ oldGraph E (K+1) n z ∧
      ∃ G : Copy E.H B A, G.j = ((oldClass g A).inside g).j ∧
        Nonempty (Placement E.H B.test B.sets) ∧
        ∀ d : O, Solves (B:=E) P z (result g G d z) := by
  intro E
  have b := ready g h
  let G := ((oldClass g A).inside g).move (G:=E.H) (Equiv.refl _) (fun _ _ => Iff.rfl) rfl
  exact ⟨⟨b.names,b.hc,b.vl,b.no⟩,graph_named _ z path,G,rfl,⟨G.placement g⟩,
    fun d => solution (B:=E) (P:=P) g G d (oldRange g h) z⟩

#print axioms historyFormula
#print axioms history_truth
#print axioms vertex
#print axioms namedExecution
end R5HighBack
