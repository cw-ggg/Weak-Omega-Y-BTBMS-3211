import R5WLateTickets
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WLate.Route
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {n : ℕ} {M : Thin.Model true (n+1) V}
  {B : Rows M.toHeadData} {F : Source M.toHeadData n B.Occ} {t : Event F}
  (A : Route F t)

def event (z : Old V) : Event F := paid F (A.pick z).1 (A.pick z).2

theorem range (u : Event F) : (∃ i, A.event i = u) ↔ middle F < u ∧ u < t := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨by_row F (by simp [event,row,R5WChart.middle,paid,R5WChart.single,site]),A.good i⟩
  rintro ⟨l,h⟩
  obtain ⟨x,b,rfl⟩ := interval l h
  obtain ⟨z,f⟩ := A.cover x b h
  exact ⟨z,by rw [event,f]⟩

theorem bind {z : X → Old V} (c : Context M Γ) (u : Var Γ (old ∘ z))
    (Q : X → Old V → Num V → Bool → Prop)
    (d : ∀ {Y : Type} {Δ : Set (Y → U)}, Context M Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ r : Y → Old V, Var Δ (old ∘ r) → ∀ i : Y → Num V, Var Δ (nat ∘ i) → ∀ a,
      Test M.toHeadData Δ (fun y => Q (π y) (r y) (i y) a)) :
    Test M.toHeadData Γ (fun y => Q y (A.pick (z y)).1.val.1 (A.pick (z y)).1.val.2 (A.pick (z y)).2) := by
  let H := M.toHeadData
  let p := fun y r i a => Fits (A.pick (z y)) r i a ∧ Q y r i a
  refine Test.congr (P := fun y => ∃ r i a, p y r i a) (c.exObj ?_) ?_
  · intro Y Δ c₁ π m r v
    refine c₁.exNum ?_
    intro Z Θ c₂ ρ h i l
    have one (a) : Test H Θ (fun y => p (π (ρ y)) (r (ρ y)) (i y) a) := by
      refine Test.and ?_ (d c₂ (π ∘ ρ) (m.trans h) (r ∘ ρ) (h.var v) i l a)
      apply (A.test a).comp (fun y : Z => ((z (π (ρ y)),r (ρ y)),i y))
      rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,q⟩,rfl⟩⟩,rfl⟩)
      · exact l
      · exact h.var v
      obtain rfl : j = old := q
      exact (m.trans h).var u
    exact ((one false).or (one true)).congr fun _ => Bool.exists_bool.symm
  intro y
  refine ⟨?_,fun h => ⟨_,_,_,⟨rfl,rfl⟩,h⟩⟩
  rintro ⟨r,i,b,⟨e,f⟩,h⟩
  rw [e,f];exact h

variable (code : ∀ x, F.code x = (B.ticket x).val)
include code

theorem ticket_read (a : Bool) : Def V (up {old} F.code)
    (fun z => A.pick z.1 = (z.2,a)) := by
  let H := M.toHeadData
  have v : Term {old} (old (V := V)) := .inl rfl
  let Γ := up {old (V := V)} F.code
  have p : Def V Γ (fun z => ∃ r i, Fits (A.pick z.1) r i a ∧
      NameCode.pair H r (OldInduction.old H i) = B.ticket z.2) := by
    refine HullTriangle.exOld H ?_
    intro Y Δ π m r l
    refine Def.ex (S := fun z : Y × Num V => Fits (A.pick (π z.1).1) (r z.1) z.2 a ∧
      NameCode.pair H (r z.1) (OldInduction.old H z.2) = B.ticket (π z.1).2) ?_ (numbers H)
    let Θ := up Δ (nat (V := V))
    let ρ : Y × Num V → Y := Prod.fst
    let i : Y × Num V → Num V := Prod.snd
    have k : Map Θ Δ ρ := Map.fst Δ nat
    have q : Term Θ (nat ∘ i) := Term.snd _ _
    have h := m.trans k
    have t : Term Θ (fun z => (B.ticket (π (ρ z)).2).val) := by
      simp_rw [← code]; exact h.term (Term.snd _ _)
    refine Def.and ?_ (Rows.pair_def (H := H) (r := r ∘ ρ) (i := i) (z := fun z => B.ticket (π (ρ z)).2)
      t (k.term l) q)
    apply (A.test a).read.comp (fun z => (((π (ρ z)).1,r (ρ z)),i z))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,f⟩,rfl⟩⟩,rfl⟩)
    · exact q
    · exact k.term l
    obtain rfl : j = old := f
    exact h.term (v.fst _)
  refine p.congr ?_
  rintro ⟨z,x⟩
  constructor
  · rintro ⟨r,i,⟨e,f⟩,g⟩
    obtain ⟨p,q⟩ := NameCode.pair_inj g
    exact Prod.ext (Subtype.ext (e.trans (Prod.ext p (OldInduction.old_inj H q)))) f
  intro h
  change A.pick z = (x,a) at h
  exact ⟨_,_,by rw [h]; exact ⟨⟨rfl,rfl⟩,rfl⟩⟩

theorem ev (D : Five M.toHeadData (n+2)) : Eval V {old} (events F D).code A.event := by
  let C := events F D
  let Γ := up {old (V := V)} C.code
  have v : Term {old} (old (V := V)) := .inl rfl
  have p : Def V Γ (fun z => ∃ a x, A.pick z.1 = (x,a) ∧ paid F x a = z.2) := by
    refine Def.any (p := fun a (z : Old V × Event F) => ∃ x, A.pick z.1 = (x,a) ∧ paid F x a = z.2) M.height ?_
    intro a
    have s := stamp_def D 3 a (Γ := up Γ F.code) (fun z => F.key z.2)
      (fun j => (F.read j).comp Prod.snd (by rintro _ rfl;exact Term.snd _ _))
      ((Term.snd _ _).fst F.code)
    have r : Def V (up Γ F.code) (fun z => paid F z.2 a = z.1.2) := s.congr fun z =>
      (stamp_inj D).eq_iff.trans (Subtype.val_injective.eq_iff (a := paid F z.2 a) (b := z.1.2))
    refine Def.ex (S := fun z : (Old V × Event F) × B.Occ => A.pick z.1.1 = (z.2,a) ∧ paid F z.2 a = z.1.2) (Def.and ?_ r) F.cover
    apply (A.ticket_read code a).comp (fun z : (Old V × Event F) × B.Occ => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = old := h
    exact (v.fst _).fst _
  refine p.congr fun z => ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨a,x,e,h⟩
  rw [event,e]; exact h
end
end R5WLate.Route
