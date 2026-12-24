import R5WReselectEarly
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WReselect
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}
  {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}

namespace Request
variable (X : Request M R D Q A₀)
local notation "H₀" => M.toHeadData
local notation "g₀" => Classical.choose (execute M X.pre)
open BoundedDef R5WArrivals R5WSample R5WWindows R5WGoodPart
open R5WChart (middle trim_iff grid Rows)

theorem early : Ready X.pre g₀ (rightCut (R5WChart.vacant H₀ n)) :=
  R5WReselect.ready R X.names X.ad X.k X.costOpen X.h X.F X.adm X.priority (R5WKeys.localKey X.names X.read)

theorem inputs (e) : Inputs M X.pre e :=
  R5WReselect.bare_inputs R X.names X.ad X.k X.costOpen X.h X.F X.adm X.priority (R5WKeys.localKey X.names X.read) e

theorem seen : SeenAt X.pre g₀ (middle _) := by
  have run := (execute M X.pre).choose_spec.1
  have later : Paid X.pre g₀ := by
    intro t l ne many small
    obtain ⟨q,r,c,d⟩ := vacant_later (B := X.pre) g₀ t l ne many small
    exact ⟨q,r,c,.inl (.inl d)⟩
  exact (all_windows run run rfl (fun _ _ => Iff.rfl) (R5WCrossStep.frozen X.mat _)
    (.ofDef (R5WCrossStep.Safe.stock R X.names X.ad)) X.inputs X.early later).2 _

theorem active : ActiveTest X.rows := by
  have w : Var {BoundedDef.old} (BoundedDef.old (V := V)) := rfl
  refine ⟨Rows.active_def _ (r := Prod.fst) (i := Prod.snd) (.inl (w.fst _)) (Term.snd _ _),?_⟩
  intro b
  obtain ⟨c,q⟩ := X.seen b
  have d : Bare.Endpoint.Local.Def M.toHeadData {BoundedDef.old} (fun x => Mem (part V) x c) :=
    .mem (.inl rfl) (.const _ (.old c.property))
  refine ⟨_,(d.fst nat).and (Safe.active R X.names),?_⟩
  rintro ⟨x,i⟩ m
  exact (and_congr_left (fun _ => q x (m _ (w.fst _)))).trans (trim_iff (R5WFreeze.rows R X.names) X.pre g₀ x i).symm

def Decomposition (i : Fin (n+1)) :=
  let Z := X.pre.raw X.pre.first
  let T := R5WBlocks.pool R X.d M.toHeadData X.key X.r
  let picked := X.pre.picked (view V (execute M X.pre).choose) X.pre.first
  ∃ B : R5WGoodPart.Blocks M.toHeadData Z T (Used X.audit i) X.letters.code,
    R5WGoodPart.Payments B (Set.range X.u) picked

structure PriceData where
  G : Fin (n+1) → Type
  [order : ∀ i, LinearOrder (G i)]
  L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)
  archive : R5WPrices.Archive X.audit L
  code : archive.letters = X.letters
  price : ∀ i, Prices (L i)

attribute [instance] PriceData.order

theorem priced (s : ∀ i, X.Decomposition i) : Nonempty X.PriceData := by
  have slot (i) : SmallLetters X.audit X.letters i ∧ NoLetters X.audit X.letters i := by
    obtain ⟨B,pay⟩ := s i
    refine ⟨B.bound pay X.names X.raw_bound,?_⟩
    intro v ad lt valid
    refine B.stop pay X.names X.h X.letters.inj ad valid X.F X.adm ?_ X.chosen.2.2.1 (fun {_ _} l => lt _ _ l)
    rintro x ⟨j,rfl⟩
    have best := X.chosen.2.1
    have cost := X.r.sizeFirst
    have h := X.h
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    exact best.selected cost j
  obtain ⟨G,o,L,c,e,⟨p⟩⟩ := R5WGoodPart.archive X.audit X.letters X.h
    X.active (fun i => (slot i).1) (fun i => (slot i).2)
  exact ⟨G,L,c,e,p⟩
end Request
end
end R5WReselect
