import R5HighFuseHead

/-! 统一控制旧集上任意固定有限元的可读见证。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HullClosure HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : ℕ}

abbrev Vec (V : ℕ → U → U → Prop) (n : ℕ) := Fin n → Old V
abbrev Terms (Γ : Set (X → U)) (f : X → Vec V n) :=
  ∀ i, Term Γ (fun x => (f x i).val)

theorem terms_cons {x : X → Old V} {s : X → Vec V n}
    (h : Term Γ (old ∘ x)) (p : Terms Γ s) : Terms Γ (fun z => Fin.cons (x z) (s z)) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero,Function.comp_def,old] using h
  | succ i => simpa only [Fin.cons_succ] using p i

theorem allVec (H : HeadData V) {P : X → Vec V n → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → Vec V n, Terms Δ y → Def V Δ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) := by
  induction n generalizing X with
  | zero =>
    let e : Vec V 0 := Fin.elim0
    exact (h id (fun _ a => .inl a) (fun _ => e) (fun i => i.elim0)).congr
      fun x => ⟨fun t y => (Subsingleton.elim e y) ▸ t,fun a => a e⟩
  | succ n ih =>
    have q : Def V Γ (fun x => ∀ a, ∀ s : Vec V n, P x (Fin.cons a s)) := by
      refine allOld H ?_
      intro Y Δ π u a t
      refine ih ?_
      intro Z Θ ρ w s l
      exact h _ (u.trans w) _ (terms_cons (x := a ∘ ρ) (w.term t) l)
    exact q.congr fun x => ⟨fun r y => by simpa using r (y 0) (Fin.tail y),fun p _ _ => p _⟩

abbrev Within (a : Old V) (s : Vec V n) := ∀ i, Mem (part V) (s i) a
abbrev Query (H : HeadData V) (P : Vec V n → Cut H → Prop) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} {s : Y → Vec V n} {q : Y → Cut H},
    Terms Δ s → Term Δ (label ∘ q) → Def V Δ (fun y => P (s y) (q y))

namespace Base
variable (B : Base H)
include B in
theorem single (a : Old V) (P : Old V → Cut H → Prop)
    (p : Def V (up {old} label) (fun z => P z.1 z.2))
    (total : ∀ x, Mem (part V) x a → ∃ y, P x y) (mono : ∀ x, Monotone (P x)) :
    ∃ q, ∀ x, Mem (part V) x a → P x q := by
  obtain ⟨A,h,law,mix,_⟩ := B.names.arithmetic
  letI := numOrder H
  obtain ⟨proj⟩ := EdgeCode.projections B.names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H B.hc B.vl
  let C : Resources H A := ⟨ls,proj,B.no⟩
  by_cases ne : ∃ x, Mem (part V) x a
  · obtain ⟨g,f,t⟩ := B.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) a ne
    let Q := fun (n : Num V) q => ∃ x : Old V, Graph.Entry (part V) g (OldInduction.old H n) x ∧ P x q
    have small : Def V (up {nat} label) (fun z => Q z.1 z.2) := by
      refine exOld H ?_
      intro Y Δ π w x u
      refine (entry_old_def (H := H) (z := fun _ => g) (x := OldInduction.old H ∘ Prod.fst ∘ π)
        (Term.const _) (w.term ((show Term {nat} (nat (V:=V)) from .inl rfl).fst label)) u).and ?_
      apply p.comp (fun y => (x y,(π y).2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact w.term (Term.snd _ _)
      obtain rfl : j = old := hj
      exact u
    have ok (n) : ∃ q, Q n q := by
      obtain ⟨x,e,_⟩ := f.2 _ (NatPlus.mem H n)
      obtain ⟨q,pq⟩ := total x ((t _).mpr ⟨_,e⟩)
      exact ⟨q,x,e,pq⟩
    obtain ⟨q,r⟩ := C.bound Q small ok (by
      rintro _ _ _ l ⟨x,e,k⟩
      exact ⟨x,e,mono x l k⟩)
    refine ⟨q,fun x m => ?_⟩
    obtain ⟨i,e⟩ := (t x).mp m
    obtain ⟨n,rfl⟩ := NatPlus.numbers H i (f.domain e)
    obtain ⟨y,d,b⟩ := r n
    exact f.single d e ▸ b
  obtain ⟨q,_⟩ := B.above a
  exact ⟨q,fun x m => (ne ⟨x,m⟩).elim⟩

include B in
theorem uniform (a : Old V) (P : Vec V n → Cut H → Prop) (p : Query H P)
    (total : ∀ s, Within a s → ∃ q, P s q) (mono : ∀ s, Monotone (P s)) :
    ∃ q, ∀ s, Within a s → P s q := by
  induction n with
  | zero =>
    let e : Vec V 0 := Fin.elim0
    obtain ⟨q,h⟩ := total e (fun i => i.elim0)
    exact ⟨q,fun s _ => Subsingleton.elim e s ▸ h⟩
  | succ n ih =>
    let Q := fun x q => ∀ s : Vec V n, Within a s → P (Fin.cons x s) q
    have d : Def V (up {old} label) (fun z => Q z.1 z.2) := by
      refine allVec H ?_
      intro Y Δ π w s u
      refine (Def.finite H.omega (fun i => mem_old_def (y := fun _ => a) (u i) (Term.const _))).imp ?_
      exact p (q := Prod.snd ∘ π) (terms_cons (x := Prod.fst ∘ π)
        (w.term ((show Term {old} (old (V:=V)) from .inl rfl).fst label)) u) (w.term (Term.snd _ _))
    have ok (x) (m : Mem (part V) x a) : ∃ q, Q x q := by
      refine ih (fun s q => P (Fin.cons x s) q) ?_ ?_ (fun _ => mono _)
      · intro Y Δ s q u v
        exact p (q := q) (terms_cons (x := fun _ => x) (Term.const _) u) v
      intro s hs
      apply total
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using m
      | succ i => simpa only [Fin.cons_succ] using hs i
    obtain ⟨q,r⟩ := B.single a Q d ok (fun _ _ _ l t s h => mono _ l (t s h))
    exact ⟨q,fun s h => by simpa using r (s 0) (h 0) (Fin.tail s) (fun i => h i.succ)⟩

end Base
end R5HighFuse
