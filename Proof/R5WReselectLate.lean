import R5WReselectFull
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselect.Paid
open R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5KProgram R5WCode R5WHistory
open R5WFreeze (slots)
open R5WSelection (Covers refill Agree)
open R5WCrossStep (sheet)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "scan₀" => d.archive.groups.scan (grid M) d.price
local notation "cut₀" => R5WSelection.cut R D X.names X.P d.archive.groups (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "S₁" => full X d
local notation "read₀" => readable X d
local notation "w₀" => covers X d
local notation "H₀" => M.toHeadData
theorem decks (active : R5WGoodPart.ActiveTest X.rows) : AllDecks S₁ := by
  intro t ne
  obtain ⟨T⟩ := has_route d.archive d.price active t ne
  have eq (i x) : cut₀ (T.event i) x = position R D T X.names X.P i x :=
    R5WSelection.late R D X.names X.P d.archive.groups (grid M) d.price d.archive.paid
      (fun _ => rfl) (T.pick i).1 (T.pick i).2 x
  refine ⟨T.event,T.range,T.ev (fun _ => rfl) (grid M),lt_test d.archive d.price T,?_,?_⟩
  · refine (key_test R D T X.names X.P (R5WKeys.localKey X.names X.read)).congr ?_
    intro z
    rw [← eq,← eq]; rfl
  refine (name_test R D T X.names X.P).congr ?_
  intro z
  rw [← eq]; rfl

theorem init : Test H₀ {BoundedDef.old} ((S₀).picked (view V g₀) (middle Z₀)) := by
  have seen := X.seen
  let B := X.pre
  have eq := same_middle d.archive.groups d.price (slots R X.names) (sheet R X.names X.ad X.k X.costOpen)
    B.data (S₀).data X.costOpen X.names X.h X.F X.adm
  refine Test.unary ((S₀).picked_def (known_view (.const g₀)) (e := fun _ => middle Z₀)
    (x := id) (.const _) (.inl rfl)) ?_
  exact eq ▸ seen

theorem localCut (t) : Bare.Endpoint.Local.Calc H₀ {BoundedDef.old} (cut₀ t) :=
  R5WSelection.local_read R D X.names X.P d.archive.groups (grid M) d.price d.archive.paid
    (fun _ => rfl) rfl t

theorem inputs (t) : Inputs M S₁ t :=
  inputAt R (c := cut₀ t) (names' := X.names) (ad := X.ad) (p := X.costOpen) rfl rfl
    (R5WKeys.localKey X.names X.read) X.priority (localCut X d t)

theorem late : R5WWindows.Paid S₀ g₀ := by
  obtain ⟨run,_,_,eq,_⟩ := same X d
  have h := init X d
  rw [eq] at h
  exact R5WLate.transport eq rfl (R5WLate.later run (registered X d).1 (inputs X d) h (decks X d X.active))

theorem windows : R5WSample.Windows S₀ g₀ ∧ ∀ t, SeenAt S₀ g₀ t := by
  have shared : Common X.pre (S₀) := R5WChart.shared d.archive.groups d.price (slots R X.names)
    (sheet R X.names X.ad X.k X.costOpen) X.pre.data (S₀).data X.costOpen X.names X.h X.F X.adm
  have run := (execute M S₀).choose_spec.1
  have early := (R5WWindows.same_right shared (execute M X.pre).choose_spec.1 run).mp X.early
  obtain ⟨r,_,_,eq,agree⟩ := same X d
  exact R5WWindows.all_windows run r eq (fun t => (agree t).mem) (registered X d).1
    (.ofDef (R5WCrossStep.Safe.stock R X.names X.ad)) (inputs X d) early (late X d)

theorem physical : R5WLimits.Physical M S₁ := by
  have key := R5WKeys.localKey X.names X.read
  refine ⟨X.priority,?_,?_⟩
  · intro b
    have q := (R5WCrossStep.Safe.stock R X.names X.ad).and (R5WFreeze.Safe.name R X.names (localCut X d (S₁).first) b)
    apply R5WFreeze.Safe.square
    exact (q.comp Prod.snd (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)).and
      (R5WFreeze.Safe.key key (localCut X d _))
  intro e _ b
  apply R5WFreeze.Safe.square
  exact ((R5WFreeze.Safe.name R X.names (localCut X d e) b).comp Prod.snd
    (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)).and (R5WFreeze.Safe.key key (localCut X d e))
end
end R5WReselect.Paid
