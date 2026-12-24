import R5WDescentEvents

/-! A full fibre can be tested for badness by quantifying just one old graph. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K L S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]

theorem allNum (H : HeadData V) {P : X → Num V → Prop}
    (q : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → Num V, Term Δ (fun z => (y z).val) → Def V Δ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) :=
  (q Prod.fst (BoundedDef.Map.fst Γ nat) Prod.snd (Term.snd _ _)).all (numbers H)

def At (H : HeadData V) (g : Old V) (j : Num V) (r : Old V) :=
  Graph.Entry (part V) g (OldInduction.old H j) r

theorem at_def (H : HeadData V) {g r : X → Old V} {j : X → Num V}
    (f : Term Γ (fun x => (g x).val)) (t : Term Γ (fun x => (j x).val))
    (u : Term Γ (fun x => (r x).val)) : Def V Γ (fun x => At H (g x) (j x) (r x)) :=
  entry_old_def (H := H) (x := OldInduction.old H ∘ j) f t u

structure Pool (C : Events V E) (T : E → Table (Old V) L K S) (a : L) : Prop where
  member : Def V (up {C.code} old) (fun z => (T z.1).member z.2 ∧ (T z.1).name z.2 = a)
  less : Def V (up (up {C.code} old) old)
    (fun z => (T z.1.1).key z.1.2 < (T z.1.1).key z.2)

namespace Pool
variable {T : E → Table (Old V) L K S} {a : L} (p : Pool C T a)
include p in
theorem bit (H : HeadData V) {A : Raw (Tests V)}
    (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    Def V {C.code} (fun t => ∃ v, (T t).candidate D a v) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  let Γ := up {C.code} (old (V := V))
  have t : Term {C.code} C.code := .inl rfl
  have g : Term Γ (fun z => z.2.val) := Term.snd _ _
  have dom : Def V Γ (fun z => Graph.OnDomain (part V) z.2 (NatPlus.wObj H)) :=
    HullCatalog.on_def H (x := Prod.snd) (y := fun _ => NatPlus.wObj H) g (Term.const _)
  have inside : Def V Γ (fun z => ∀ j r, At H z.2 j r →
      (T z.1).member r ∧ (T z.1).name r = a) := by
    refine allNum H ?_
    intro Y Δ π m j u
    refine allOld H ?_
    intro Z Θ ρ n r v
    have k := m.trans n
    refine (at_def H (g := fun z => (π (ρ z)).2) (j := j ∘ ρ) (r := r)
      (k.term g) (n.term u) v).imp ?_
    apply p.member.comp (fun z => ((π (ρ z)).1,r z))
    rintro _ (rfl|⟨⟨l,hl⟩,rfl⟩)
    · exact v
    obtain rfl : l = C.code := hl
    exact k.term (t.fst old)
  have desc : Def V Γ (fun z => ∀ j k, j < k → ∀ r s, At H z.2 j r → At H z.2 k s →
      (T z.1).key s < (T z.1).key r) := by
    refine allNum H ?_
    intro Y Δ π m j u
    refine allNum H ?_
    intro Z Θ ρ n k v
    refine (Def.mem (n.term u) v).imp ?_
    refine allOld H ?_
    intro W Λ σ b r w
    refine allOld H ?_
    intro J Ξ τ c s l
    let d := b.trans c
    let f := (m.trans n).trans d
    let G := fun x => (π (ρ (σ (τ x)))).2
    refine (at_def H (g := G) (j := j ∘ ρ ∘ σ ∘ τ) (r := r ∘ τ)
      (f.term g) (d.term (n.term u)) (c.term w)).imp ?_
    refine (at_def H (g := G) (j := k ∘ σ ∘ τ) (r := s) (f.term g) (d.term v) l).imp ?_
    apply p.less.comp (fun z => (((π (ρ (σ (τ z)))).1,s z),r (τ z)))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨o,ho⟩,rfl⟩⟩,rfl⟩)
    · exact c.term w
    · exact l
    obtain rfl : o = C.code := ho
    exact f.term (t.fst old)
  apply ((dom.and (inside.and desc)).ex (olds H)).congr
  intro e
  constructor
  · rintro ⟨g,onD,mem,strict⟩
    choose v atV uniq using fun n => onD.2 _ (NatPlus.mem H n)
    have rep : Represents H g v := ⟨onD, fun n y =>
      ⟨fun m => (uniq n y m).symm,fun eq => eq ▸ atV n⟩⟩
    exact ⟨v,adm.symm ▸ (show Admissible H v from ⟨g,rep⟩),
      fun n => mem n _ (atV n),fun {j k} l => strict j k l _ _ (atV j) (atV k)⟩
  rintro ⟨v,ad,mem,strict⟩
  rw [adm] at ad
  obtain ⟨g,onD,read⟩ := ad
  refine ⟨g,onD,fun j r a => ?_,fun j k l r s u w => ?_⟩
  · rw [← (read j r).mp a]; exact mem j
  rw [← (read j r).mp u,← (read k s).mp w]; exact strict l
end Pool
#print axioms allNum
#print axioms at_def
#print axioms Pool.bit
end R5WDescent
