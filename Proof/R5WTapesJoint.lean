import R5WTapesRuns
import R5WRender

/-! 一份价格、重签与末切检查共用同一个比较程序和最短历史。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5WTapes
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCode R5KProgram
open R5WHistory (Extra Verified Book)
noncomputable section
variable {k : Nat} {A : Decoder k} {T : BitTest (good k)} {Q : Extra k}

abbrev extra (A : Decoder k) (Q : Extra k) := (R5WRebase.extra A).and
  ((R5WTerminal.queryCheck k).and ((coloursCheck k).and ((bareCheck k).and Q)))

abbrev checks (A : Decoder k) (Q : Extra k := R5WSiblings.unitCheck k) :=
  R5WRender.paidChecks A (extra A Q)

theorem joint (c : Certified A T) (l : A.Linear) (Q : Extra k := R5WSiblings.unitCheck k) :
    ∃ E : Decoder k, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = A.output ∧ E.audit = A.audit ∧ E.compare = A.compare ∧
      ∀ i, A.SafeWords i → E.SafeWords i := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WRender.paidJoint c l (extra A Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro N _ _ Y R i ne e
  obtain ⟨z,h⟩ := w R i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,⟨x,y,l⟩,rest⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,⟨(R5WRebase.audit_congr R b _).mpr x,
    (R5WRebase.decode_congr R b _).mpr y,(R5WRebase.col_congr R b _).mpr l⟩,rest⟩

theorem project {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    {R : RawModel W} {x : N} (h : (checks A Q).check R x) : (R5WTerminal.checks A Q).check R x := by
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,_,_,_,_,_,_,_,_,a,b,_,_,rest⟩ := h
  exact ⟨r,s,q,p,d,f,m,a,⟨α,β,γ,b⟩,rest⟩

theorem verified (w : Verified A (checks A Q)) : Verified A (R5WTerminal.checks A Q) := by
  intro N _ _ Y R i ne e
  obtain ⟨z,h⟩ := w R i ne e
  exact ⟨z,fun j g => project (h j g)⟩

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d h : Num V → Num V}

theorem terminal (b : Book R H A (checks A Q) d h) : Book R H A (R5WTerminal.checks A Q) d h := by
  refine ⟨b.history,b.least,b.clock,b.rest,b.words,b.index,b.basicGraph,b.start,b.finish,?_,
    fun i => project (b.finalCheck i)⟩
  intro i j l
  obtain ⟨e,x,r,p,z,t⟩ := b.next i j l
  exact ⟨e,x,r,p,project z,t⟩

theorem checked (names : BareRun.Named H) (book : Book R H A (checks A Q) d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ i, Marked R A (d i)) :
    Source R A d ∧ R5WTerminal.Tapes R d ∧ R5WRender.Laws R A ∧ R5WKeys.Sound R A ∧
    R5WRender.Inspected R d ∧ R5WRender.Shifts R ∧ (∀ s t i, Bare R s t i) ∧ ∀ i, Q.check R (d i) := by
  have src := (R5WRebase.checked R names (terminal book) ad fall ok).1
  obtain ⟨b,laws,_,shifts,_,tail⟩ := R5WLinkPrices.checked_layers R names book.finalCheck ad fall
  have seen := R5WRender.inspected R names src book ad fall (fun i => (tail i).1)
  have tests (i) := (tail i).2.2.2.2.2
  exact ⟨src,tapes R names book ad fall src laws b.sound seen (fun i => (tests i).1),laws,b.sound,
    seen,shifts,bare (k := k) names ad fall (fun i => (tests i).2.1),fun i => (tests i).2.2⟩

theorem history (names : BareRun.Named H) (cert : Certified A T) (v : Verified A (checks A Q))
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ i, Marked R A (d i)) :
    ∃ h, Book R H A (checks A Q) d h ∧ Book R H A (R5WTerminal.checks A Q) d h ∧
      R5WTerminal.Tapes R d ∧ ∀ i, Q.check R (d i) := by
  obtain ⟨h,b⟩ := R5WHistory.histories R names cert v ad ok
  obtain ⟨_,p,_,_,_,_,_,e⟩ := checked names b ad fall ok
  exact ⟨h,b,terminal b,p,e⟩

/-- 先固定验史程序，再量化命名模型、旧列、任意表及物理查询。 -/
theorem fixed (k : Nat) (Q : Extra k := R5WSiblings.unitCheck k) :
    ∃ (A : Decoder k) (T : BitTest (good k)), Certified A T ∧ A.Linear ∧ Verified A (checks A Q) ∧
    ∀ {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}, BareRun.Named H →
    ∀ [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) (d : Num V → Num V),
      Admissible H (OldInduction.old H ∘ d) → (∀ i j, i < j → Earlier R (d j) (d i)) →
      (∀ i, Marked R A (d i)) → ∃ h, Book R H A (checks A Q) d h ∧
        Book R H A (R5WTerminal.checks A Q) d h ∧ R5WTerminal.Tapes R d ∧
        (∀ s t i, Bare R s t i) ∧ ∀ i, Q.check R (d i) := by
  obtain ⟨A,T,c,l⟩ := R5WInternal.available k
  obtain ⟨E,cert,lin,v,_⟩ := joint c l Q
  refine ⟨E,T,cert,lin,v,?_⟩
  intro U V H names _ _ R d ad fall ok
  obtain ⟨t,b⟩ := R5WHistory.histories R names cert v ad ok
  obtain ⟨_,film,_,_,_,_,q,e⟩ := checked names b ad fall ok
  exact ⟨t,b,terminal b,film,q,e⟩
end
end R5WTapes
