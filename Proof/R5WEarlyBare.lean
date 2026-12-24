import R5WEarlyCuts
import R5WEarlyOrbit
import R5WWindows

/-! 原预执行的右切采样有同时读出所有内部时刻的旧方块图。 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5WEarly
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WArrivals R5WModelReview R5WSample
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {W : Num V → Old V → Prop}

theorem next_mem (run : P.run g) {u e : E} (a : Adjacent u e) :
    (P.base (view V g) e).member = P.picked (view V g) u := by
  funext x
  apply propext
  refine ⟨fun t => (P.merge_eq run _ _).mp (t.2 _ a.1),fun t => ⟨?_,?_⟩⟩
  · intro l
    exact (a.1.not_ge (l.le.trans (P.bottom _))).elim
  intro y l
  exact (P.merge_eq run _ _).mpr (prior_pick M P run (a.2 _ l) x t)

theorem start (r : Def V (up {nat} old) (fun z => W z.1 z.2)) :
    Stage H (up {nat} old) (W ∘ Prod.fst) (fun z => W z.1 z.2) := by
  refine ⟨r,Often.always ?_⟩
  intro b
  exact ⟨_,Bare.Endpoint.Local.Def.mem ((Bare.Endpoint.Local.Term.snd H _ _).fst _)
    (Bare.Endpoint.Local.Term.snd H _ _),fun _ m _ h => h _ (m _ (.inl rfl))⟩

open R5WFreeze (bareSetup rows slots sheet rank Keys Matches)
open R5WChart (grid vacant Event bareDue middle bare_before)
noncomputable section
variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {u : Num V → Old V} {A : Raw (Tests V)} (a : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
  (priority : OnSquares M (fun x y => (rank R a p).rank x ≤ (rank R a p).rank y))
  (key : R5WFreeze.Safe.LocalKey M.toHeadData k)
include priority key
local notation "S₀" => bareSetup R a ad k p h F adm
local notation "scan₀" => R5WChart.Rows.bare (grid M) (rows R a)
local notation "g₀" => Classical.choose (execute M S₀)
local notation "vac₀" => vacant M.toHeadData n
local notation "bit₀" => Bit S₀ g₀ (rightCut vac₀)

theorem advance {l r : Num V → Event vac₀} (time : Timing vac₀ r) (adj : ∀ i, Adjacent (l i) (r i))
    (lt : ∀ i, l i < middle vac₀)
    (t : Stage M.toHeadData (up {nat} old) (W ∘ Prod.fst)
      (fun z => (S₀).picked (view V g₀) (l z.1) z.2)) :
    Stage M.toHeadData (up {nat} old) (W ∘ Prod.fst)
      (fun z => (S₀).picked (view V g₀) (r z.1) z.2) := by
  have run := (execute M S₀).choose_spec.1
  have c := cursor (D := grid M) (B := rows R a) time (R5WFreeze.Safe.clear_read R a)
  have q : Panel M S₀ g₀ r W :=
    ⟨fun i => bare_inputs R a ad k p h F adm priority key (r i),
      t.congr fun z => iff_of_eq (congrFun (next_mem run (adj z.1)).symm z.2),
      keys key c,names R a c⟩
  have m : Matches R a ad scan₀ k S₀ := ⟨rfl,rfl,rfl⟩
  refine q.picked run (R5WChart.stamped _ _) (R5WFreeze.frozen m _) ?_ ?_
  · intro i
    exact (lt_of_le_of_lt ((S₀).bottom _) (adj i).1).ne'
  intro i
  rw [next_mem run (adj i)]
  exact Test.unary ((S₀).picked_def (known_view (.const g₀)) (e := fun _ => l i) (x := id)
    (.const _) (.inl rfl)) (before R a ad k p h F adm priority key _ (lt i))

theorem transition : Stage M.toHeadData (up {nat} old) (bit₀ ∘ Prod.fst)
    (fun z => bit₀ (A.S z.1) z.2) := by
  choose l f s using bridge vac₀ h
  obtain ⟨v,w⟩ := times a h f s
  have mid := advance R a ad k p h F adm priority key (W := bit₀) v f (bare_before vac₀)
    (start (H := M.toHeadData) (W := bit₀) (bit_def S₀ g₀ (right_read (grid M))))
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
  exact squares (Q := bit₀) a h (bit_def S₀ g₀ (right_read (grid M)))
    (fun i => before R a ad k p h F adm priority key _ (bare_before _ i))
    (transition R a ad k p h F adm priority key)

theorem ready : R5WWindows.Ready S₀ g₀ (rightCut vac₀) := by
  have run := (execute M S₀).choose_spec.1
  have sq := bare_squares R a ad k p h F adm priority key
  refine .inl (.inr (of_squares run (p := rightCut vac₀) ?_ sq))
  letI := numOrder M.toHeadData
  exact fun _ _ l => (R5WChart.bare_strict vac₀).monotone l
end
end R5WEarly
