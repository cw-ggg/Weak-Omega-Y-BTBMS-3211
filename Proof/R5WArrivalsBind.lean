import R5WArrivalsLocal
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

def Ren (Δ : Set (Y → U)) (Γ : Set (X → U)) (π : Y → X) := ∀ f ∈ Γ, f ∘ π ∈ Δ

theorem Ren.var {π : Y → X} (r : Ren Δ Γ π) {f : X → U} (a : Var Γ f) : Var Δ (f ∘ π) := r f a

theorem Ren.trans {Z : Type} {Θ : Set (Z → U)} {π : Y → X} {ρ : Z → Y}
    (a : Ren Δ Γ π) (b : Ren Θ Δ ρ) : Ren Θ Γ (π ∘ ρ) := fun f l => b _ (a f l)

structure Context (M : Thin.Model true (n+1) V) (Γ : Set (X → U)) : Prop where
  names : Nonempty (BareRun.Named M.toHeadData)
  collect : Gather V Γ

theorem ctx (p : BareRun.Named M.toHeadData) {c : X → U} (r : SortCode M.toHeadData c) :
    Context M {c} := ⟨⟨p⟩,gather M p r⟩

theorem Context.extend {c : Y → U} (t : Context M Γ) (r : SortCode M.toHeadData c) : Context M (up Γ c) :=
  ⟨t.names,t.collect.extend M t.names.some r⟩

theorem Context.allObj (t : Context M Γ) {p : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Context M Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Old V, Var Δ (old ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∀ y, p z y) :=
  (h (t.extend (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t.collect (objects _)

theorem Context.exObj (t : Context M Γ) {p : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Context M Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Old V, Var Δ (old ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∃ y, p z y) :=
  (h (t.extend (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t.collect (objects _)

theorem Context.allNum (t : Context M Γ) {p : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Context M Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Num V, Var Δ (nat ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∀ y, p z y) :=
  (h (t.extend (nums _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t.collect (nums _)

theorem Context.exNum (t : Context M Γ) {p : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Context M Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Num V, Var Δ (nat ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∃ y, p z y) :=
  (h (t.extend (nums _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t.collect (nums _)

theorem Context.allOrd (t : Context M Γ) {p : X → O M.toHeadData → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Context M Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → O M.toHeadData, Var Δ (mark ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∀ y, p z y) :=
  (h (t.extend (ords _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t.collect (ords _)

theorem Context.exOrd (t : Context M Γ) {p : X → O M.toHeadData → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Context M Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → O M.toHeadData, Var Δ (mark ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∃ y, p z y) :=
  (h (t.extend (ords _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t.collect (ords _)

structure Inputs (M : Thin.Model true (n+1) V) (P : Setup C M.toHeadData n K S) (e : E) : Prop where
  priority : OnSquares M (fun x y => P.p.rank x ≤ P.p.rank y)
  key : Test M.toHeadData (up {old} old) (fun z => (P.raw e).key z.1 < (P.raw e).key z.2)
  same : Test M.toHeadData (up {old} old) (fun z => (P.raw e).name z.1 = (P.raw e).name z.2)
  named : Test M.toHeadData (up {old} (mark (H := M.toHeadData))) (fun z => (P.raw e).name z.1 = ↑z.2)
  fixed : ∀ a, Test M.toHeadData {old} (fun z => (P.raw e).name z = a)
  slot : Def M.toHeadData (up (up {old} nat) (mark (H := M.toHeadData))) (fun z => P.slots.atSlot z.1.1 z.1.2 z.2)

theorem Inputs.rank (q : Inputs M P e) :
    Test M.toHeadData (up {old} old) (fun z => P.p.rank z.1 ≤ P.p.rank z.2) := by
  have t : Var {old} (old (V := V)) := rfl
  refine ⟨P.p.compare (x := Prod.fst) (y := Prod.snd) (.inl (t.fst _)) (.inl (Var.snd _ _)),fun b => ?_⟩
  obtain ⟨f,l⟩ := q.priority.restrict b
  refine ⟨_,Def.entry (Term.const _ (.old f.property)) ((t.fst _).term _) (Term.snd _ _ _),fun z h => ?_⟩
  have a := h _ (t.fst _)
  have c := h _ (Var.snd _ _)
  rw [← Image.entry_part M.toHeadData f z.1 z.2,l]
  exact (and_iff_right a).trans (and_iff_right c)
end R5WArrivals
