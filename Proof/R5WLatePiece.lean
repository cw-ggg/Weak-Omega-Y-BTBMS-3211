import R5WLateRec

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WDescent R5WChoose R5WArrivals R5WEarly
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} [LinearOrder E] {C : Events V E}
  {e : Old V → E} {W R : Old V → Old V → Prop}

namespace Piece
structure Match (A : Piece H) (e : Old V → E) (W R : Old V → Old V → Prop) : Prop where
  lt : ∀ i j, Mem (part V) i A.b → Mem (part V) j A.b → (A.Before i j ↔ e i < e j)
  mem : ∀ i y, Mem (part V) i A.b → Mem (part V) y A.b →
    (W i y ↔ Mem (part V) y A.seed ∧ ∀ j, Mem (part V) j A.b → e j < e i → R j y)
  val : ∀ i y, Mem (part V) i A.b → Mem (part V) y A.b →
    ∀ v, Reads A.b v (W i) → (A.rule ((i,y),v) ↔ R i y)

variable {A : Piece H} (f : A.Match e W R)
include f in
theorem prior (s i : Old V) (m : Mem (part V) i A.b)
    (q : ∀ j, Mem (part V) j A.b → e j < e i → ∀ y, Mem (part V) y A.b →
      (Graph.Entry (part V) s j y ↔ R j y)) :
    ∀ y, Mem (part V) y A.b → (A.Input s i y ↔ W i y) := by
  intro y my
  rw [f.mem _ _ m my]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun mj => ?_)
  rw [f.lt j i mj m]
  exact forall_congr' fun lt => q j mj lt y my

variable (clock : Stamped C) (ev : BoundedDef.Eval V {old} C.code e)
include f clock ev

theorem sound (rd : BoundedDef.Def V (up {old} old) (fun z => R z.1 z.2))
    (s t : Old V) (m : Mem (part V) t A.b) (p : A.Valid s t) :
    ∀ i, Mem (part V) i A.b → ¬ A.Before t i → ∀ y, Mem (part V) y A.b →
      (Graph.Entry (part V) s i y ↔ R i y) := by
  have a : Term H {old} (old (V := V)) := .inl rfl
  have u := Def.mem a (.const H (.old A.b.property))
  have r := (A.before_def (i := fun _ => t) (y := id) (.const H (.old t.property)) a).neg
  have d := (R5WFreeze.Safe.entry_old_def (z := fun _ => s) (x := Prod.fst) (y := Prod.snd)
    (Term.const H (.old s.property)) (a.fst old) (Term.snd H _ _)).forget
  have h := (Def.mem (Term.snd H {old (V := V)} (old (V := V))) (.const H (.old A.b.property))).forget
  apply ticket_induction H clock ev (u.forget.imp (r.forget.imp ((h.imp (d.iff rd)).all (BoundedDef.olds H))))
  intro i ih mi le y my
  obtain ⟨v,hv,l⟩ := p i mi le
  have eq := prior f s i mi (fun j mj lt => ih j lt mj fun a => le ((f.lt _ _ m mi).mpr
    (((f.lt _ _ m mj).mp a).trans lt)))
  exact (l _ my).trans (f.val _ _ mi my v fun z mz => (hv _ mz).trans (eq _ mz))

variable {A' : Piece M.toHeadData}
omit f in
theorem complete (f : A'.Match e W R)
    (rd : BoundedDef.Def V (up {old} old) (fun z => R z.1 z.2)) :
    ∀ t, Mem (part V) t A'.b → ∃ s, A'.Valid s t := by
  let H := M.toHeadData
  let A := A'
  have a : Term H {old} (old (V := V)) := .inl rfl
  have u := Def.mem a (.const H (.old A.b.property))
  have r := (A.valid_def (s := Prod.snd) (t := Prod.fst) (Term.snd H _ _) (a.fst old)).ex (olds H)
  apply ticket_induction H clock ev (u.imp r).forget
  intro t ih mt
  obtain ⟨s,h⟩ := (R5WFreeze.Safe.square (M := M) (P := A.ReadBack) A.read_def).restrict A.b
  have hist (j) (mj : Mem (part V) j A.b) (l : e j < e t) (y) (my : Mem (part V) y A.b) :
      Graph.Entry (part V) s j y ↔ R j y := by
    rw [h,and_iff_right mj,and_iff_right my]
    have q (v) (p : A.Valid v j) := sound f clock ev rd v j mj p j mj
      (fun g => ((f.lt j j mj mj).mp g).false) y my
    obtain ⟨v,p⟩ := ih _ l mj
    exact ⟨fun ⟨w,b,k⟩ => (q w b).mp k,fun c => ⟨v,p,(q v p).mpr c⟩⟩
  obtain ⟨z,d⟩ := (R5WFreeze.Safe.square (M := M) (P := A.EvalRow s) (A.eval_def s)).restrict A.b
  have input (i) (mi : Mem (part V) i A.b) (l : e i ≤ e t) :=
    prior f s i mi fun j mj r => hist j mj (r.trans_le l)
  have repr (i) : ∃ v, Reads A.b v (A.Input s i) := R5WFreeze.Safe.slice (A.input_def
    (s := fun _ => s) (i := fun _ => i) (y := id) (.const H (.old s.property)) (.const H (.old i.property)) a) A.b
  have row (i) (mi : Mem (part V) i A.b) (l : e i ≤ e t) (y) (my : Mem (part V) y A.b) :
      Graph.Entry (part V) z i y ↔ R i y := by
    rw [d,and_iff_right mi,and_iff_right my]
    have q (v) (p : Reads A.b v (A.Input s i)) := f.val _ _ mi my v fun x mx =>
      (p _ mx).trans (input i mi l x mx)
    obtain ⟨v,p⟩ := repr i
    exact ⟨fun ⟨w,b,k⟩ => (q w b).mp k,fun c => ⟨v,p,(q v p).mpr c⟩⟩
  refine ⟨z,fun i mi l => ?_⟩
  have le := le_of_not_gt (fun h => l ((f.lt _ _ mt mi).mpr h))
  have q := prior f z i mi fun j mj lt => row j mj (lt.le.trans le)
  obtain ⟨v,p⟩ := repr i
  have hit : Reads A.b v (W i) := fun x mx => (p _ mx).trans (input i mi le x mx)
  refine ⟨v,fun x mx => (hit _ mx).trans (q x mx).symm,fun y my => ?_⟩
  exact (row i mi le y my).trans (f.val _ _ mi my v hit).symm
end Piece
end R5WLate
