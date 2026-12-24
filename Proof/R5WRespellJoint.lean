import R5WRespellRuns
import R5WTapesRead
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WRespell
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCode R5KProgram
open R5WHistory (Extra Verified Book)
noncomputable section
variable {k : Nat} {A : Decoder k} {T : BitTest (good k)}

abbrev extra (A : Decoder k) (Q : Extra k) := (R5WKeys.audit A).and ((R5WRender.audit A).and
  ((R5WRender.shift k).and ((R5WRender.check k).and ((bareCheck k).and ((R5WTapes.coloursCheck k).and Q)))))

abbrev checks (A : Decoder k) (Q : Extra k := R5WSiblings.unitCheck k) :=
  R5WTerminal.checks A (extra A Q)

theorem joint (c : Certified A T) (l : A.Linear) (Q : Extra k := R5WSiblings.unitCheck k) :
    ∃ E : Decoder k, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = A.output ∧ E.audit = A.audit ∧ E.compare = A.compare ∧
      ∀ i, A.SafeWords i → E.SafeWords i := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WTerminal.joint c l (extra A Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro N _ _ Y R i ne e
  obtain ⟨z,h⟩ := w R i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,n,h',α,β,γ,δ⟩ := h j g
  refine ⟨r,s,q,p,d,f,n,h',α,?_,?_,δ⟩
  · have eq : EntryLT R E = EntryLT R A := by funext x y;rw [EntryLT,EntryLT,b]
    simpa only [R5WKeys.audit,R5WKeys.Guard,R5WKeys.Rule,R5WKeys.Flat,R5WBlocks.EarlierCol,eq,b] using β
  have eq : EntryLT R E = EntryLT R A := by funext x y;rw [EntryLT,EntryLT,b]
  simpa only [R5WRender.audit,R5WRender.guard,R5WRender.Law,R5WInternal.Core,WordLT,eq,b] using γ

variable {U X K I : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder I] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n (WithBot K) (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V (WithBot K)}
  {g : U} {Q : Extra k} {d h : Num V → Num V}
  {ord : R5WKeys.TextOrder R H I}

theorem checked (scale : R5WRender.Scale R ord K) (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i)))
    (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
    (book : Book R H A (checks A Q) d h) (adm : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (ok : ∀ i, Marked R A (d i))
    (pool : ∀ i, R5WBlocks.member H R d (u i)) :
    R5WTerminal.Runs R F g d ∧ R5WTerminal.Tapes R d ∧ ∀ i, Q.check R (d i) := by
  obtain ⟨src,_,_,_,tail⟩ := R5WRebase.checked R names book adm fall ok
  have w (i) := (tail i).2
  have laws := R5WRender.laws A R names adm fall (fun i => (w i).2.1)
  have sound := R5WKeys.sound A R names adm fall (fun i => (w i).1)
  have seen := R5WRender.inspected R names src book adm fall (fun i => (w i).2.2.2.1)
  exact ⟨runs scale value m first run src pool laws sound
    (R5WRender.shifts (m := k) R names adm fall (fun i => (w i).2.2.1)) seen
    (bare_keep R names adm fall (fun i => (w i).2.2.2.2.1)),
    R5WTapes.tapes R names book adm fall src laws sound seen (fun i => (w i).2.2.2.2.2.1),
    fun i => (w i).2.2.2.2.2.2⟩
end
end R5WRespell
