import R5WArrivalsInduction
import R5WFreezeBare
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WArrivals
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

include names in
theorem named (d : Calc H {old} c) :
    Def H (up {old} (mark (H := H))) (fun z => label R H z.1 (c z.1) = ↑z.2) := by
  have t : Term H {old} (old (V := V)) := .inl rfl
  refine (d.fst (mark (H := H))).bind (numbers H) (S := fun z => label R H z.1.1 z.2 = ↑z.1.2) ?_
  exact (Safe.consult_def R names (u := fun z : (Old V × O H) × Num V => z.1.1)
    (t := Prod.snd) (d := fun z => z.1.2) ((t.fst _).fst _) (Term.snd H _ _)
    ((Term.snd H _ _).fst _)).congr fun _ => (label_iff R).symm

include names in
theorem equal (d : Calc H {old} c) :
    Def H (up {old} old) (fun z => label R H z.1 (c z.1) = label R H z.2 (c z.2)) := by
  have q := named R names d
  let Δ := up {old (V := V)} (old (V := V))
  have b : Def H Δ (fun z => ∀ a : O H, label R H z.1 (c z.1) = ↑a ↔ label R H z.2 (c z.2) = ↑a) := by
    refine Safe.allOrd ?_
    intro Y Γ π l a r
    have t : Term H {old} (old (V := V)) := .inl rfl
    refine Def.iff ?_ ?_
    · apply q.comp (fun y => ((π y).1,a y))
      rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
      · exact r
      obtain rfl : j = old := h
      exact l.term (t.fst _)
    apply q.comp (fun y => ((π y).2,a y))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact r
    obtain rfl : j = old := h
    exact l.term (Term.snd H _ _)
  refine b.congr fun z => ?_
  constructor
  · intro h
    cases p : label R H z.1 (c z.1) using WithBot.recBotCoe with
    | coe a => exact ((h a).mp p).symm
    | bot =>
      cases l : label R H z.2 (c z.2) using WithBot.recBotCoe with
      | coe a => exact p.symm.trans ((h a).mpr l)
      | bot => rfl
  intro h a;rw [h]

variable {u : Num V → Old V} {ad : Admissible M.toHeadData u} {names' : BareRun.Named M.toHeadData}
    {P' : Setup C M.toHeadData n K (O M.toHeadData)} {p : Ranking M.toHeadData}

theorem inputs (table : P'.raw e = sheet R names' ad k p c)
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
end R5WArrivals
