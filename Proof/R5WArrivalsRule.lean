import R5WArrivalsHit
import R5WChangesRegister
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

/-- A positive recurrence in the earlier flags of just one cut. -/
def Permit (P : Setup C H n K S) (g : U) (e : E) (β : Label H) (A : O H → Prop) (a : O H) :=
  zero H < a ∧ ∃ h, Issued H a h ∧ Graph.OnDomain (part V) h (NatPlus.wObj H) ∧
    ∀ i x, At H h i x → (∀ j c, P.slots.atSlot x j c → c < a) ∧
      P.hit (P.base (view V g) e) ((P.raw e).name x) x ∧
      ((P.raw e).name x = β ∨ ∃ b, b < a ∧ (P.raw e).name x = ↑b ∧ A b)

theorem Permit.mono {A B : O M.toHeadData → Prop} {a : O M.toHeadData} {β : Label M.toHeadData}
    (h : Permit P g e β A a) (l : ∀ b, b < a → A b → B b) : Permit P g e β B a := by
  obtain ⟨p,y,u,v,w⟩ := h
  refine ⟨p,y,u,v,fun i x t => ?_⟩
  obtain ⟨s,r,d⟩ := w i x t
  refine ⟨s,r,d.imp_right ?_⟩
  rintro ⟨b,m,n,z⟩
  exact ⟨b,m,n,l _ m z⟩

variable {β : Label M.toHeadData}

def Selects (P : Setup C H n K S) (g : U) (e : E) (β : Label H) := ∀ x,
  P.picked (view V g) e x ↔ P.hit (P.base (view V g) e) ((P.raw e).name x) x ∧
    ((P.raw e).name x = β ∨ ∃ b : O H, (P.raw e).name x = ↑b ∧ P.kept (view V g) b e)

theorem selects (v : P.run g) (e : E) : ∃ β, Selects P g e β := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨b,_,_,_,l⟩ := (P.table g).first P.h P.D P.adm
  let W := view V g
  have init : ∃ a, ∀ x, view V g (P.tick e (R5WClock.prepare H)) x ↔
      P.hit (P.base W e) ((P.raw e).name x) x ∧ (P.raw e).name x = a := by
    by_cases eq : e = P.first
    · refine ⟨↑(zero H),fun x => (P.prep_eq v e x).trans ?_⟩
      exact ⟨fun h => ⟨h.1,h.2.1 eq⟩,fun h => ⟨h.1,fun _ => h.2,fun n => (n eq).elim⟩⟩
    refine ⟨b e,fun x => ?_⟩
    rw [P.prep_hit v l,← (P.same_fibre _ e _ (fun h => (eq h).elim)).2]
    constructor
    · intro h
      have r : (P.raw e).name x = b e := (P.hit_bad_name h).1
      exact ⟨r.symm ▸ h,r⟩
    exact fun h => h.2 ▸ h.1
  obtain ⟨a,k⟩ := init
  refine ⟨a,fun x => ?_⟩
  rw [Setup.picked,k]
  constructor
  · rintro (⟨h,r⟩|⟨t,m,h⟩)
    · exact ⟨h,.inl r⟩
    have r : (P.raw e).name x = ↑t := (P.hit_bad_name h).1
    exact ⟨r.symm ▸ h,.inr ⟨_,r,m⟩⟩
  rintro ⟨h,r|⟨t,m,u⟩⟩
  · exact .inl ⟨h,r⟩
  exact .inr ⟨t,u,m ▸ h⟩

theorem persist (v : P.run g) (clock : Stamped C) (f : P.Frozen (view V g))
    {a : O M.toHeadData} {y : Old V} (pos : zero M.toHeadData < a) (i : Issued M.toHeadData a y)
    (onD : Graph.OnDomain (part V) y (NatPlus.wObj M.toHeadData))
    (m : ∀ j x, At M.toHeadData y j x → P.picked (view V g) e x ∧
      ∀ k b, P.slots.atSlot x k b → b < a) : P.kept (view V g) a e := by
  let H := M.toHeadData
  have test : BoundedDef.Def V {C.code} (fun u => u ≤ e → P.kept (view V g) a u) := by
    have t : BoundedDef.Term {C.code} C.code := .inl rfl
    exact (C.le (g := id) (h := fun _ => e) t (.const _)).imp
      (P.kept_def (known_view (.const g)) (e := id) (a := fun _ => a) t (.const _))
  suffices all : ∀ u, u ≤ e → P.kept (view V g) a u from all e le_rfl
  apply clock.induction H test
  intro u ih l
  refine (P.kept_eq v _ _).mpr ⟨pos,fun t lt => ih _ lt (lt.le.trans l),y,i,onD,fun j x r => ?_⟩
  obtain ⟨p,s⟩ := m j x r
  have pu := prior_pick M P v l x p
  refine ⟨pu,?_,s⟩
  rcases f _ _ (R5WChanges.present v pu) with b|⟨k,c,q,b⟩
  · rw [b];exact WithBot.bot_lt_coe _
  rw [b];exact WithBot.coe_lt_coe.mpr (s _ _ q)

theorem recurrence (v : P.run g) (clock : Stamped C) (f : P.Frozen (view V g))
    (h : Selects P g e β) (a : O M.toHeadData) :
    P.kept (view V g) a e ↔ Permit P g e β (fun b => P.kept (view V g) b e) a := by
  constructor
  · intro keep
    obtain ⟨pos,_,y,i,d,m⟩ := (P.kept_eq v _ _).mp keep
    refine ⟨pos,y,i,d,fun j x l => ?_⟩
    obtain ⟨r,n,s⟩ := m j x l
    obtain ⟨t,w⟩ := (h x).mp r
    refine ⟨s,t,w.imp_right ?_⟩
    rintro ⟨b,z,k⟩
    rw [z] at n
    exact ⟨b,WithBot.coe_lt_coe.mp n,z,k⟩
  rintro ⟨pos,y,i,d,m⟩
  refine persist v clock f pos i d ?_
  intro j x l
  obtain ⟨s,t,w⟩ := m j x l
  refine ⟨(h x).mpr ⟨t,w.imp_right ?_⟩,s⟩
  rintro ⟨b,_,n,k⟩
  exact ⟨b,n,k⟩
end R5WArrivals
