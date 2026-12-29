import R5HighFusePure

/-! 旧集的任意固定有限次积。旧部以纯公式分离出所需的位。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HeadClock
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {n k r : ℕ}

abbrev Args (Γ : Set (X → Old V)) (s : X → Vec V n) := ∀ i, Term Γ (fun x => s x i)
abbrev PureRow (P : Vec V n → Old V → Prop) :=
  ∀ {Y : Type} {Δ : Set (Y → Old V)} {s : Y → Vec V n} {x : Y → Old V},
    Args Δ s → Term Δ x → PureDef (part V) Δ (fun y => P (s y) (x y))

theorem args_cons {x : X → Old V} {s : X → Vec V n}
    (h : Term Γ x) (p : Args Γ s) : Args Γ (fun z => Fin.cons (x z) (s z)) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using h
  | succ i => simpa only [Fin.cons_succ] using p i

theorem every (a : Old V) {P : X → Vec V n → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → Old V)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → Vec V n, Args Δ y → PureDef (part V) Δ (fun z => P (π z) (y z))) :
    PureDef (part V) Γ (fun x => ∀ y, P x y) := by
  induction n generalizing X with
  | zero =>
    let e : Vec V 0 := Fin.elim0
    exact (h id (fun _ u => .inl u) (fun _ => e) (fun i => i.elim0)).congr
      fun x => ⟨fun t y => (Subsingleton.elim e y) ▸ t,fun p => p e⟩
  | succ n ih =>
    have q : PureDef (part V) Γ (fun x => ∀ b, ∀ s : Vec V n, P x (Fin.cons b s)) := by
      refine PureDef.all a ?_
      intro Y Δ π u b t
      refine ih ?_
      intro Z Θ ρ w s l
      exact h _ (u.trans w) _ (args_cons (x := b ∘ ρ) (w.term t) l)
    exact q.congr fun x => ⟨fun r y => by simpa using r (y 0) (Fin.tail y),fun p _ _ => p _⟩

structure Box (a : Old V) (n : ℕ) where
  bound : Old V
  code : Vec V n → Old V → Prop
  pure : PureRow code
  total : ∀ s, Within a s → ∃ z, Dom bound z ∧ code s z
  inj : ∀ s t z, code s z → code t z → s = t

namespace Box
variable {a : Old V}

theorem existsBox (H : HeadData V) (a : Old V) (n : ℕ) : Nonempty (Box a n) := by
  induction n with
  | zero =>
    let b := NatPlus.wObj H
    exact ⟨b,fun _ _ => True,fun {_ _ _ _} _ t =>
      (PureDef.eq t t).congr fun _ => by simp,
      fun _ _ => ⟨_,NatPlus.mem H (BareNumbers.numbers H).zero,trivial⟩,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨B⟩ := ih
    obtain ⟨b,h⟩ := TestGraphs.product H.model a B.bound
    let f := fun (s : Vec V (n+1)) z =>
      ∃ y, B.code (Fin.tail s) y ∧ Graph.Pair (part V) z (s 0) y
    refine ⟨b,f,?_,?_,?_⟩
    · intro Y Δ s x u v
      refine PureDef.ex a ?_
      intro Z Θ π w y t
      exact (B.pure (s := fun z => Fin.tail (s (π z))) (fun i => w.term (u i.succ)) t).and
        (PureDef.pair (w.term v) (w.term (u 0)) t)
    · intro s m
      obtain ⟨y,l,d⟩ := B.total (Fin.tail s) (fun i => m i.succ)
      obtain ⟨z,q⟩ := Image.pair H.model (s 0) y
      exact ⟨z,(h z).mpr ⟨_,m 0,y,l,q⟩,y,d,q⟩
    rintro s t z ⟨x,d,p⟩ ⟨y,e,q⟩
    obtain ⟨l,rfl⟩ := p.injective q
    have w := B.inj _ _ _ d e
    funext i
    cases i using Fin.cases with
    | zero => exact l
    | succ i => exact congrFun w i

variable (B : Box a (k+1))

def read (g : Old V) (s : Vec V k) (x : Old V) :=
  ∃ z, Dom g z ∧ B.code (Fin.cons x s) z

theorem read_def {s : X → Vec V k} {g x : X → Old V} (w : Term Γ g) (u : Args Γ s)
    (v : Term Γ x) : PureDef (part V) Γ (fun y => B.read (g y) (s y) (x y)) := by
  refine PureDef.ex a ?_
  intro Y Δ π m z t
  exact (PureDef.mem t (m.term w)).and
    (B.pure (args_cons (x := x ∘ π) (s := s ∘ π) (m.term v) (fun i => m.term (u i))) t)

theorem store (H : HeadData V) {P : Vec V k → Old V → Prop} (p : PureRow P) :
    ∃ g, ∀ s x, Within a s → Dom a x → (B.read g s x ↔ P s x) := by
  let F := fun z => ∀ s x, B.code (Fin.cons x s) z → P s x
  have d : PureDef (part V) {id} F := by
    refine every a ?_
    intro Y Δ π m s u
    refine PureDef.all a ?_
    intro Z Θ ρ w x t
    have v : Args Θ (s ∘ ρ) := fun i => w.term (u i)
    exact (B.pure (args_cons t v) ((m.trans w).term (show Term {id} id from .inl rfl))).imp (p v t)
  obtain ⟨g,h⟩ := d.trace H B.bound
  refine ⟨g,fun s x m l => ⟨?_,?_⟩⟩
  · rintro ⟨z,t,c⟩
    exact ((h z).mp t).2 s x c
  intro e
  obtain ⟨z,b,c⟩ := B.total _ (Form.cons_in l m)
  refine ⟨z,(h z).mpr ⟨b,?_⟩,c⟩
  intro u y k
  have q := B.inj _ _ z c k
  have r : x = y := by simpa using congrFun q 0
  have w : s = u := by simpa using congrArg Fin.tail q
  exact w ▸ r ▸ e
end Box
end R5HighFuse
