import R5WReselectRequest
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WReselect
open R5WArrivals R5WSample R5WModelReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)

open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {e : E}
open R5WInternal R5WFreeze
variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  (names : BareRun.Named H) {k : Keys V K} {c : Old V → Num V}

variable {u : Num V → Old V} {ad : Admissible M.toHeadData u} {names' : BareRun.Named M.toHeadData}
    {P' : Setup C M.toHeadData n K (O M.toHeadData)} {p : Ranking M.toHeadData}

theorem inputAt (table : P'.raw e = R5WCrossStep.sheet R names' ad k p c)
    (sl : P'.slots = slots R names') (key : Safe.LocalKey M.toHeadData k)
    (priority : OnSquares M (fun x y => P'.p.rank x ≤ P'.p.rank y))
    (d : Calc M.toHeadData {old} c) : Inputs M P' e := by
  let H := M.toHeadData
  refine ⟨priority,?_,?_,?_,?_,?_⟩
  · rw [table];exact .ofDef (Safe.converse (P := fun x y => k.value y (c y) < k.value x (c x)) (Safe.key key d))
  · rw [table];exact .ofDef (equal R names' d)
  · rw [table];exact .ofDef (named R names' d)
  · rw [table];exact fun a => .ofDef (Safe.name R names' d a)
  rw [sl]
  have t : Term H {old} (old (V := V)) := .inl rfl
  exact Safe.slot_def R names' (x := fun z : (Old V × Num V) × O H => z.1.1)
    (i := fun z => z.1.2) (a := Prod.snd) ((t.fst _).fst _) ((Term.snd H _ _).fst _) (Term.snd H _ _)

section
open R5WFreeze (rows Keys)
open R5WCrossStep (bareSetup Matches)
open R5WEarly
open HullTriangle
open R5WChart (grid vacant Event bareDue middle bare_before)
noncomputable section
variable {W : Num V → Old V → Prop}
  {u : Num V → Old V} {A : Raw (Tests V)} (a : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
  (priority : OnSquares M (fun x y => p.rank x ≤ p.rank y))
  (key : R5WFreeze.Safe.LocalKey M.toHeadData k)
include priority key
local notation "S₀" => R5WCrossStep.bareSetup R a ad k p h F adm
local notation "scan₀" => R5WChart.Rows.bare (grid M) (rows R a)
local notation "g₀" => Classical.choose (execute M S₀)
local notation "vac₀" => vacant M.toHeadData n
local notation "bit₀" => Bit S₀ g₀ (rightCut vac₀)

theorem bare_inputs (t : R5WChart.Event (R5WChart.vacant M.toHeadData n)) : Inputs M S₀ t := by
  refine inputAt R (c := (scan₀).cut t) (names' := a) (ad := ad) (p := p) rfl rfl key priority ?_
  apply Safe.locate
  have time := Safe.bare_time (grid M) t
  have v := time.comp (Δ := up {old (V := V)} nat) Prod.snd
    (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)
  exact ((Safe.below (Safe.clear_read R a)).and v).congr fun _ => ((scan₀).slot _ _ _).symm

theorem before (e : R5WChart.Event (R5WChart.vacant M.toHeadData n))
    (l : e < R5WChart.middle _) : SeenAt S₀ g₀ e := by
  have m : R5WCrossStep.Matches R a ad scan₀ k S₀ := ⟨rfl,rfl,rfl⟩
  exact beforeMiddle (execute M S₀).choose_spec.1 (R5WCrossStep.frozen m _) (.ofDef (R5WCrossStep.Safe.stock R a ad))
    (fun t _ => bare_inputs R a ad k p h F adm priority key t) e l

theorem advance {l r : Num V → Event vac₀} (time : Timing vac₀ r) (adj : ∀ i, Adjacent (l i) (r i))
    (lt : ∀ i, l i < middle vac₀)
    (t : R5WEarly.Stage M.toHeadData (up {nat} old) (W ∘ Prod.fst)
      (fun z => (S₀).picked (view V g₀) (l z.1) z.2)) :
    R5WEarly.Stage M.toHeadData (up {nat} old) (W ∘ Prod.fst)
      (fun z => (S₀).picked (view V g₀) (r z.1) z.2) := by
  have run := (execute M S₀).choose_spec.1
  have c := R5WEarly.cursor (D := grid M) (B := rows R a) time (R5WFreeze.Safe.clear_read R a)
  have q : Panel M S₀ g₀ r W :=
    ⟨fun i => bare_inputs R a ad k p h F adm priority key (r i),
      t.congr fun z => iff_of_eq (congrFun (next_mem run (adj z.1)).symm z.2),
      R5WEarly.keys key c,R5WEarly.names R a c⟩
  have m : R5WCrossStep.Matches R a ad scan₀ k S₀ := ⟨rfl,rfl,rfl⟩
  refine q.picked run (R5WChart.stamped _ _) (R5WCrossStep.frozen m _) ?_ ?_
  · intro i
    exact (lt_of_le_of_lt ((S₀).bottom _) (adj i).1).ne'
  intro i
  rw [next_mem run (adj i)]
  exact Test.unary ((S₀).picked_def (known_view (.const g₀)) (e := fun _ => l i) (x := id)
    (.const _) (.inl rfl)) (before R a ad k p h F adm priority key _ (lt i))

theorem transition : R5WEarly.Stage M.toHeadData (up {nat} old) (bit₀ ∘ Prod.fst)
    (fun z => bit₀ (A.S z.1) z.2) := by
  choose l f s using bridge vac₀ h
  obtain ⟨v,w⟩ := times a h f s
  have mid := advance R a ad k p h F adm priority key (W := bit₀) v f (bare_before vac₀)
    (R5WEarly.start (H := M.toHeadData) (W := bit₀) (bit_def S₀ g₀ (right_read (grid M))))
  exact advance R a ad k p h F adm priority key (W := bit₀) (l := l) (r := bareDue vac₀ ∘ A.S) w s
    (fun i => (s i).1.trans (bare_before _ _)) mid

theorem bare_squares : OnSquares M (fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧
    view V g₀ ((S₀).tick (bareDue vac₀ i) (R5WClock.merge M.toHeadData)) y) := by
  have run := (execute M S₀).choose_spec.1
  have same : (fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧
      view V g₀ ((S₀).tick (bareDue vac₀ i) (R5WClock.merge M.toHeadData)) y) =
      (fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧ bit₀ i y) := by
    funext x y
    exact propext (exists_congr fun i => and_congr Iff.rfl ((S₀).merge_eq run _ _))
  rw [same]
  exact R5WEarly.squares (Q := bit₀) a h (bit_def S₀ g₀ (right_read (grid M)))
    (fun i => before R a ad k p h F adm priority key _ (bare_before _ i))
    (transition R a ad k p h F adm priority key)

theorem ready : R5WWindows.Ready S₀ g₀ (rightCut vac₀) := by
  have run := (execute M S₀).choose_spec.1
  have sq := bare_squares R a ad k p h F adm priority key
  refine .inl (.inr (of_squares run (p := rightCut vac₀) ?_ sq))
  letI := numOrder M.toHeadData
  exact fun _ _ l => (R5WChart.bare_strict vac₀).monotone l
end
end
end R5WReselect
