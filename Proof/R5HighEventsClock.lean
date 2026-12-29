import R5HighEventsStamp

/-! 从每行事件位的有界定义构造真实事件集、可读字典积时钟和先后关系。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5HighEvents.Grid
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base)
open R5HighAux.Old (Time)
noncomputable section
variable {B : Base} {K n : ℕ} {X : Type} {Γ : Set (X → B.U)} {G : Grid K n B}

def Detectable (G : Grid K n B) := ∀ {X : Type} {Γ : Set (X → B.U)} (i : Fin (n+6))
  (t : X → Time K B), (∀ j, Term Γ (fun x => mark (ofLex (t x) j))) →
  Def B.V Γ (fun x => G.Valid (toLex (i,t x)))

namespace Detectable
variable (D : G.Detectable)
include D

theorem search (P : X → Stage K n B → Prop)
    (p : ∀ {Y : Type} {Δ : Set (Y → B.U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ (i : Fin (n+6)) (t : Y → Time K B), (∀ j, Term Δ (fun y => mark (ofLex (t y) j))) →
        Def B.V Δ (fun y => P (π y) (toLex (i,t y)))) :
    Def B.V Γ (fun x => ∃ e : G.E, P x e.val) := by
  have a : Def B.V Γ (fun x => ∃ i t, G.Valid (toLex (i,t)) ∧ P x (toLex (i,t))) := by
    refine Def.any B.H.height fun i => exTime ?_
    intro Y Δ π m t l
    exact (D i t l).and (p π m i t l)
  refine a.congr fun x => ⟨?_,?_⟩
  · rintro ⟨i,t,q,h⟩; exact ⟨⟨_,q⟩,h⟩
  rintro ⟨⟨s,h⟩,q⟩
  obtain ⟨⟨i,t⟩,rfl⟩ := toLex.surjective s
  exact ⟨i,t,h,q⟩

theorem cover : ∃ b, ∀ u, Mem B.V u b ↔ ∃ e : G.E, mark (stamp e.val) = u := by
  have a : Def B.V {mark} (fun x : O B.H => ∃ e : G.E, stamp e.val = x) := by
    refine D.search (fun x s => stamp s = x) ?_
    intro Y Δ π m i t l
    exact pack_def (visible i l) (m.term (.inl rfl : Term {mark} (mark (H:=B.H))))
  obtain ⟨b,sub,eq⟩ := a.separate B.H B.H.height (fun x => x.property)
  refine ⟨b,fun u => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,rfl⟩ := (bounded B.H _).mp (sub _ h)
    obtain ⟨e,rfl⟩ := (eq x).mp h
    exact ⟨e,rfl⟩
  rintro ⟨e,rfl⟩; exact (eq _).mpr ⟨e,rfl⟩

theorem via {e : X → G.E} (u : Term Γ (fun x => mark (stamp (e x).val)))
    (P : X → Stage K n B → Prop)
    (p : ∀ {Y : Type} {Δ : Set (Y → B.U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ (i : Fin (n+6)) (t : Y → Time K B), (∀ j, Term Δ (fun y => mark (ofLex (t y) j))) →
        Def B.V Δ (fun y => P (π y) (toLex (i,t y)))) :
    Def B.V Γ (fun x => P x (e x).val) := by
  refine (D.search (Γ:=Γ) (fun x s => stamp s = stamp (e x).val ∧ P x s) ?_).congr ?_
  · intro Y Δ π m i t l
    exact (pack_def (visible i l) (m.term u)).and (p π m i t l)
  intro x
  exact ⟨fun ⟨_,a,h⟩ => stamp_inj a ▸ h,fun h => ⟨e x,rfl,h⟩⟩

def events : R5WDescent.Events B.V G.E where
  code e := mark (stamp e.val)
  bound := D.cover.choose
  cover := D.cover.choose_spec
  order := by
    let f := fun e : G.E => mark (stamp e.val)
    have u : Term {f} f := .inl rfl
    refine D.via (e:=Prod.fst) (u.fst f) (fun x s => s ≤ x.2.val) ?_
    intro Y Δ π m i t l
    refine D.via (e:=Prod.snd ∘ π) (m.term (Term.snd {f} f)) (fun y s => toLex (i,t y) ≤ s) ?_
    intro Z Θ ρ r j v a
    exact (stage_lt (visible j a) (visible i (t:=t ∘ ρ) (fun k => r.term (l k)))).neg.congr
      fun _ => not_lt

def clock : R5HighPay.Clock B.H D.events (K+2) where
  key e := key e.val
  read j := by
    let f := fun e : G.E => mark (stamp e.val)
    have u : Term {f} f := .inl rfl
    refine D.via (e:=Prod.fst) (u.fst mark) (fun x s => key s j = x.2) ?_
    intro Y Δ π m i t l
    exact eq_mark (visible i l j) (m.term (Term.snd {f} mark))
  order := fun _ _ h => key_strict h

theorem induction {P : G.E → Prop} (p : Def B.V {D.events.code} P)
    (step : ∀ t, (∀ g, g < t → P g) → P t) : ∀ t, P t := D.clock.induction p step

end Detectable
end
end R5HighEvents.Grid
