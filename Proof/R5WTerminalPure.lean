import R5WTerminalSyntax
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO OneY.PairPTO.ACA Second Function Formula
open BoundedDef EdgeCode HeadClock R5WDescent R5WBranches R5WFreeze R5WInternal
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {x y z : X → Old V}

namespace Form

theorem compile (H : HeadData V) {P : X → Prop} (p : Form V Γ P)
    (read : (ℕ → Old V) → X) (slots : ℕ → Prop)
    (ok : ∀ f ∈ Γ, ∃ i, i < 7 ∧ slots i ∧ ∀ σ, f (read σ) = σ i) :
    ∃ q, Matrix false q ∧ (∀ i, q.free false i → slots i ∨ 7 ≤ i) ∧
      ∃ e : ℕ → Old V, ∀ σ : ℕ → Old V, (∀ j, 7 ≤ j → σ j = e j) → (Sat (part V) q σ ↔ P (read σ)) := by
  classical
  obtain ⟨p,m,e,d,t⟩ := p
  have each (i) : ∃ j u, (j < 7 ∧ slots j ∧ ∀ σ, e i (read σ) = σ j) ∨
      (j = i + 7 ∧ ∀ x, e i x = u) := by
    rcases d i with v|⟨u,v⟩
    · obtain ⟨j,h⟩ := ok _ v
      exact ⟨j,NatPlus.wObj H,.inl h⟩
    exact ⟨_,_,.inr ⟨rfl,v⟩⟩
  choose a b r using each
  obtain ⟨q,n,w,l⟩ := OldDef.renameOld m a (width p+8) (by
    intro i h;have := BoundedDef.free_lt h;rcases r i with u|u <;> omega)
  refine ⟨q,n,?_,fun i => b (i-7),fun σ g => (l _).trans ?_⟩
  · intro i h
    obtain ⟨j,_,rfl⟩ := w i h
    exact (r j).elim (fun h => .inl h.2.1) fun h => .inr (by omega)
  have h : σ ∘ a = fun i => e i (read σ) := by
    funext i;rcases r i with k|⟨k,v⟩
    · exact (k.2.2 σ).symm
    simp [k,g _ (show 7 ≤ i+7 by omega),v]
  rw [h]; exact t _

theorem rule (H : HeadData V) {P : Old V → Old V → Prop}
    (h : Form V {Prod.fst,Prod.snd} (fun v : Old V × Old V => P v.1 v.2)) :
    Nonempty (R5WRead.Rule V P) := by
  obtain ⟨q,m,f,e,r⟩ := h.compile H (fun σ => (σ 0,σ 5)) (fun i => i = 0 ∨ i = 5)
    (by rintro _ (rfl|rfl);exact ⟨0,by decide,.inl rfl,fun _ => rfl⟩;exact ⟨5,by decide,.inr rfl,fun _ => rfl⟩)
  exact ⟨q,m,fun i a => or_assoc.mp (f i a),e,r⟩

theorem cell (H : HeadData V) {P : Old V → Old V → Old V → Prop}
    (h : Form V {fun z => z.1.1,fun z => z.1.2,Prod.snd}
      (fun v : (Old V × Old V) × Old V => P v.1.1 v.1.2 v.2)) :
    Nonempty (R5WBodies.Cell V P) := by
  obtain ⟨q,m,f,e,r⟩ := h.compile H (fun σ => ((σ 6,σ 0),σ 5)) (fun i => i = 0 ∨ i = 5 ∨ i = 6)
    (by rintro _ (rfl|rfl|rfl)
        · exact ⟨6,by decide,by decide,fun _ => rfl⟩
        · exact ⟨0,by decide,by decide,fun _ => rfl⟩
        exact ⟨5,by decide,by decide,fun _ => rfl⟩)
  exact ⟨q,m,fun i a => by have := f i a;omega,e,r⟩

theorem ofRule {P : Old V → Old V → Prop} (t : R5WRead.Rule V P) (a : Term Γ x) (b : Term Γ y) :
    Form V Γ (fun v => P (x v) (y v)) := by
  let e := fun i v => update (update t.env 0 (x v)) 5 (y v) i
  refine ⟨t.q,t.m,e,?_,fun v => t.read _ ?_⟩
  · intro i
    by_cases h : i = 5
    · simpa [e,h] using b
    by_cases g : i = 0
    · simpa [e,g] using a
    simpa only [e,update_of_ne h,update_of_ne g] using (Term.const (Γ := Γ) (t.env i))
  intro i l; simp (disch := omega) only [e,update_of_ne]
end Form
end
end R5WTerminal
