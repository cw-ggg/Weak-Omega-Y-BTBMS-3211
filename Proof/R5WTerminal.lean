import R5WTerminalPhysical
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCode R5KProgram
open R5WHistory (Extra Verified Book)
noncomputable section
variable {k : Nat} {A : Decoder k} {T : BitTest (good k)}

abbrev checks (A : Decoder k) (Q : Extra k := R5WSiblings.unitCheck k) :=
  R5WRebase.checks A ((R5WChanges.extra A (queryCheck k)).and Q)

theorem joint (c : Certified A T) (l : A.Linear) (Q : Extra k := R5WSiblings.unitCheck k) :
    ∃ E : Decoder k, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = A.output ∧ E.audit = A.audit ∧ E.compare = A.compare ∧
      ∀ i, A.SafeWords i → E.SafeWords i := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WRebase.joint c l ((R5WChanges.extra A (queryCheck k)).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro N _ _ Y R i ne e
  obtain ⟨z,h⟩ := w R i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,n,h',⟨α,β,γ,δ⟩,ω⟩ := h j g
  refine ⟨r,s,q,p,d,f,n,h',⟨α,β,?_,δ⟩,ω⟩
  have eq : EntryLT R E = EntryLT R A := by funext x y;rw [EntryLT,EntryLT,b]
  simpa only [R5WChanges.comparison,R5WChanges.Check,R5WChanges.Paid,R5WInternal.Core,WordLT,eq,b] using γ

variable {U X K I J L : Type} {V : Nat → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder I] [LinearOrder J]
  {n : Nat} {M : Thin.Model true (n+1) V} {P : R5WChart.Source M.toHeadData n X}
  {D : Five M.toHeadData (n+2)} {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)}
  {F : Setup C M.toHeadData n K (O M.toHeadData)} {names : BareRun.Named M.toHeadData}
  {u : Num V → Old V} {ad : Admissible M.toHeadData u} {keys : Keys V K}
  {g : U} {e : R5WChart.Event P} {Q : Extra k} {d h : Num V → Num V}
  {key : Old V → L} {p p' : Ranking M.toHeadData}
  {ord : R5WKeys.TextOrder R M.toHeadData I} {parts : R5WKeys.Parts M.toHeadData I J}

theorem fields_body (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
    (cert : Certified A T) (book : Book R M.toHeadData A (checks A Q) d h)
    (adm : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (ok : ∀ i, Marked R A (d i))
    (members : ∀ i, R5WBlocks.member M.toHeadData R d (u i))
    (cmp : Compares M.toHeadData R A d key) (price : Priced M.toHeadData R p)
    (cost : F.p = rank R names p') (tr : R5WChoose.Traces M (F.actual (view V g)) F.p)
    (best : let Z := R5WBlocks.pool R d M.toHeadData key p
      letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) F.h
      Best Z F.D p.rank () u)
    (keyGraph : Safe.LocalKey M.toHeadData keys) (cut : Bare.Endpoint.Local.Calc M.toHeadData {old} (B.cut F.first))
    (complete : R5WKeys.Complete R ord parts) (reads : R5WKeys.Reads R parts keys)
    (done : ∀ a q, F.kept (view V g) a e → Issued M.toHeadData a q →
      ∀ x, Mother M.toHeadData q x → R5WKeys.lengthAt R M.toHeadData x ≤ B.cut e x)
    (pay : Runs R F g d)
    (tapes : Tapes R d) :
    let Z := R5WBlocks.pool R d M.toHeadData key p
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) F.h
    let W := view V g
    let S := F.actual W
    ∀ a q, F.kept W a e → Issued M.toHeadData a q →
      Nonempty (R5WRead.Body F.D (S F.first) (S e) Z F.slots a (Mother M.toHeadData q)) := by
  obtain ⟨src,law,dec,colours,more⟩ := R5WRebase.checked R names book adm fall ok
  have cheap := oldPrice m first run src members (fun i => (more i).1.2.1) (fun i => (more i).1.2.2.1)
    (fun i => (more i).1.2.2.2) pay
  have app := R5WRebase.append_of R names cert src adm fall
  intro Z W S a q keep issue
  exact body m first run src members cmp price cost keep issue cheap law fall keyGraph cut
    (rows m first run src members cmp price keep issue complete reads fall app colours dec
      (done _ _ keep issue) (fromScripts m first run src members keep issue complete reads colours (scripts m first run src members tapes keep issue))) best (selected m run tr)
end
end R5WTerminal
