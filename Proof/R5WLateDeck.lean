import R5WLateRows
import R5WLateReflection
import R5WLatePanel

set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WSample R5WArrivals R5WChart R5WEarly
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

structure Deck (P : Setup (events F D) M.toHeadData n K S) (t : Event F) where
  e : Old V → Event F
  range : ∀ u, (∃ i, e i = u) ↔ middle F < u ∧ u < t
  ev : BoundedDef.Eval V {old} (events F D).code e
  lt : Test M.toHeadData (up {old} old) (fun z => e z.1 < e z.2)
  key : Test M.toHeadData (up (up {old} old) old)
    (fun z => (P.raw (e z.1.1)).key z.1.2 < (P.raw (e z.1.1)).key z.2)
  named : Test M.toHeadData (up (up {old} old) (HullTriangle.mark (H := M.toHeadData)))
    (fun z => (P.raw (e z.1.1)).name z.1.2 = ↑z.2)

abbrev pre (P : Setup (events F D) M.toHeadData n K S) (g : U) (u : Event F) :=
  (P.base (view V g) u).member

theorem cut (run : P.run g) (l : middle F < t) (y : Old V) :
    pre P g t y ↔ P.picked (view V g) (middle F) y ∧ ∀ u, middle F < u → u < t → P.picked (view V g) u y := by
  have ne := (lt_of_le_of_lt (P.bottom _) l).ne'
  constructor
  · intro m
    exact ⟨(P.merge_eq run _ _).mp (m.2 _ l),fun u _ h => (P.merge_eq run _ _).mp (m.2 u h)⟩
  rintro ⟨m,h⟩
  refine ⟨fun a => (ne a).elim,fun i p => (P.merge_eq run _ _).mpr ?_⟩
  rcases le_or_gt i (middle F) with q|q
  · exact prior_pick M P run q _ m
  exact h _ q p

theorem interval {u : Event F} (lo : middle F < u) (hi : u < t) : ∃ x a, u = paid F x a := by
  rcases cases_event F u with rfl|⟨i,m,b,rfl⟩|rfl|e|rfl
  · exact (lo.not_ge (bottom _ _)).elim
  · exact (lo.not_ge (by_row F (by simp [row,R5WChart.empty,R5WChart.middle,R5WChart.single,site])).le).elim
  · exact lo.false.elim
  · exact e
  exact (hi.not_ge (top _ _)).elim

theorem base_def (P : Setup (events F D) M.toHeadData n K S) (g : U) :
    BoundedDef.Def V (up {(events F D).code} old) (fun z => pre P g z.1 z.2) :=
  (P.test (Γ := {(events F D).code}) (W := fun _ => view V g) (e := id) (known_view (.const g)) (.inl rfl)).mem

namespace Deck
variable (A : Deck P t)
theorem pos (i) : middle F < A.e i ∧ A.e i < t := (A.range _).mp ⟨_,rfl⟩

theorem readBase (g : U) : Stage M.toHeadData (up {old} old) (fun z => pre P g (A.e z.1))
    (fun z => pre P g (A.e z.1) z.2) := by
  refine ⟨?_,Often.always ?_⟩
  · refine (A.ev.fst old).bind (events F D).cover (S := fun z => pre P g z.2 z.1.2) ?_
    apply (base_def P g).comp (fun z : (Old V × Old V) × Event F => (z.2,z.1.2))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact (BoundedDef.Term.snd _ _).fst _
    obtain rfl : j = (events F D).code := h
    exact BoundedDef.Term.snd _ _
  intro b
  let H := M.toHeadData
  exact ⟨_,Def.mem ((Term.snd H _ _).fst _) (Term.snd H _ _),fun z m s w => w _ (m _ (Var.snd _ _))⟩

variable (run : P.run g) (fr : P.Frozen (view V g)) (inputs : ∀ i, Inputs M P i)
  (init : Test M.toHeadData {old} (P.picked (view V g) (middle F)))
  (seen : ∀ u, middle F < u → u < t → Test M.toHeadData {old} (pre P g u))
include run fr inputs init seen

theorem square : Test M.toHeadData (up {old} old) (fun z => P.picked (view V g) (A.e z.1) z.2) := by
  have k : PaidPanel M P g A.e (pre P g ∘ A.e) := ⟨fun _ => inputs _, A.readBase g,A.key,A.named⟩
  refine reflected (W := pre P g ∘ A.e) (R := P.picked (view V g) ∘ A.e) P.names (stamped F D) A.ev A.lt init ?_ (k.picked run (stamped F D) fr
    (fun i => (lt_of_le_of_lt (P.bottom _) (A.pos i).1).ne') (fun i => seen _ (A.pos i).1 (A.pos i).2))
  intro i y
  rw [comp_apply,cut run (A.pos i).1]
  refine and_congr Iff.rfl ⟨fun p j => p _ (A.pos j).1,?_⟩
  intro p u l h
  obtain ⟨j,rfl⟩ := (A.range u).mpr ⟨l,h.trans (A.pos i).2⟩
  exact p j h

include A in
theorem base (l : middle F < t) : Test M.toHeadData {old} (pre P g t) := by
  have sq := A.square run fr inputs init seen
  refine (init.and ((sq.comp Prod.swap ?_).all (ctx P.names (objects _)).collect (objects _))).congr ?_
  · rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact (show Var {old} (old (V := V)) from rfl).fst _
    obtain rfl : j = old := h
    exact Var.snd _ _
  intro y
  rw [cut run l]
  refine and_congr Iff.rfl ⟨?_,fun p i => p _ (A.pos i).1 (A.pos i).2⟩
  intro p u a b
  obtain ⟨i,rfl⟩ := (A.range u).mpr ⟨a,b⟩
  exact p i

include A in
theorem rows (b : Old V) : Test M.toHeadData {old} (PaidRow P g b t) := by
  let H := M.toHeadData
  have sq := A.square run fr inputs init seen
  have d : Var {old} (old (V := V)) := rfl
  refine Test.congr (P := fun s => ∃ i, Row P g b (A.e i) s) ((ctx P.names (objects H)).exObj ?_) ?_
  · intro Y Γ a π m i k
    unfold Row
    refine a.allObj ?_
    intro Z Δ _ ρ f y l
    have left := Test.ofDef (Def.mem (l.term H) (((m.trans f).var d).term H))
    have right := (Test.ofDef (Def.mem (l.term H) (.const H (.old b.property)))).and
      (lift₂ (x := i ∘ ρ) (y := y) sq (f.var k) l).neg
    exact ((left.imp right).and (right.imp left)).congr fun _ => iff_iff_implies_and_implies.symm
  intro s
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,o,e⟩ := interval (A.pos i).1 (A.pos i).2
    exact ⟨x,o,e ▸ (A.pos i).2,e ▸ h⟩
  rintro ⟨x,o,l,h⟩
  obtain ⟨i,e⟩ := (A.range _).mpr ⟨by_row F (by simp [row,R5WChart.middle,paid,R5WChart.single,site]),l⟩
  exact ⟨i,by rw [e];exact h⟩
end Deck
end R5WLate
