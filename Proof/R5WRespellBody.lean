import R5WRespellFirst
import R5WRespellRead
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5WRespell
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCode R5KProgram
open R5WHistory (Extra Verified Book)
open R5WTerminal (oldPrice)
noncomputable section
variable {k : Nat} {A : Decoder k} {T : BitTest (good k)}

variable {U X K I J L : Type} {V : Nat → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder I] [LinearOrder J]
  {n : Nat} {M : Thin.Model true (n+1) V} {P : R5WChart.Source M.toHeadData n X}
  {D : Five M.toHeadData (n+2)} {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)}
  {F : Setup C M.toHeadData n (WithBot K) (O M.toHeadData)} {names : BareRun.Named M.toHeadData}
  {u : Num V → Old V} {ad : Admissible M.toHeadData u} {keys : Keys V (WithBot K)}
  {g : U} {e : R5WChart.Event P} {Q : Extra k} {d h : Num V → Num V}
  {key : Old V → L} {p p' : Ranking M.toHeadData}
  {ord : R5WKeys.TextOrder R M.toHeadData I} {parts : R5WKeys.Parts M.toHeadData I J}

theorem fields_body (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
    (cert : Certified A T) (book : Book R M.toHeadData A (checks A Q) d h)
    (adm : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (ok : ∀ i, Marked R A (d i))
    (cmp : Compares M.toHeadData R A d key) (price : Priced M.toHeadData R p)
    (cost : F.p = rank R names p')
    (priority : R5WChoose.OnSquares M (fun x y => F.p.rank x ≤ F.p.rank y))
    (best : let Z := R5WBlocks.pool R d M.toHeadData key p
      letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) F.h
      Best Z F.D p.rank () u)
    (cut : Bare.Endpoint.Local.Calc M.toHeadData {old} (B.cut F.first))
    (complete : R5WKeys.Complete R ord parts) (scale : R5WRender.Scale R ord K)
    (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i)))
    (done : ∀ a q, F.kept (view V g) a e → Issued M.toHeadData a q →
      ∀ x, Mother M.toHeadData q x → R5WKeys.lengthAt R M.toHeadData x ≤ B.cut e x) :
    let Z := R5WBlocks.pool R d M.toHeadData key p
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) F.h
    let W := view V g
    let S := F.actual W
    ∀ a q, F.kept W a e → Issued M.toHeadData a q →
      Nonempty (R5WRead.Body F.D (S F.first) (S e) Z F.slots a (Mother M.toHeadData q)) := by
  have members : ∀ i, R5WBlocks.member M.toHeadData R d (u i) := by
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) F.h
    exact fun i => (best.valid.2.1 i).1
  have reads : R5WKeys.Reads R parts keys := by
    constructor
    intro x y i j
    rw [value,value,WithBot.coe_lt_coe,R5WRender.cut_lt complete]
  have keyGraph := R5WKeys.localKey names reads
  obtain ⟨pay,tapes,_⟩ := checked scale value m first run book adm fall ok members
  obtain ⟨src,law,dec,colours,more⟩ := R5WRebase.checked R names book adm fall ok
  have cheap := oldPrice m first run src members (fun i => (more i).1.2.1) (fun i => (more i).1.2.2.1)
    (fun i => (more i).1.2.2.2) pay
  have app := R5WRebase.append_of R names cert src adm fall
  intro Z W S a q keep issue
  have localReads : R5WTerminal.LocalReads R A F g a q := by
    constructor
    · intro x vx i j hi hj f table vi vj eq
      obtain ⟨r,all⟩ := self_read m first run src members tapes keep issue vx table
      obtain ⟨l,u,p,t,inc⟩ := all i j hi hj vi vj
      exact R5WRebase.from_spelling R (flag := R5WTerminal.markHigh R M.toHeadData) complete colours inc m reads
        l.atSite u.atSite l.real u.real p t vi vj eq
    intro x y vx vy i hi hj f h b table vi vj eq
    obtain ⟨r,all⟩ := pair_read m first run src members tapes keep issue vx vy table
    obtain ⟨l,u,p,t,inc⟩ := all i i hi hj vi vj
    exact R5WRebase.from_spelling R (flag := R5WTerminal.markHigh R M.toHeadData) complete colours inc m reads
      l.atSite u.atSite l.real u.real p t vi vj eq
  exact R5WTerminal.body m first run src members cmp price cost keep issue cheap law fall keyGraph cut
    (R5WTerminal.rows m first run src members cmp price keep issue complete reads fall app colours dec
      (done _ _ keep issue) localReads) best (R5WRespell.selected m keyGraph cut run priority)
end
end R5WRespell
