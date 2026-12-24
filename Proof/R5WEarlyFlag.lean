import R5WEarlyHit

/-! 由坏首项恢复准备名，并在每个切上展开同切签发证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WEarly
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {e : Num V → E} {W : Num V → Old V → Prop}

def Front (P : Setup C H n K S) (g : U) (u : E) (x : Old V) :=
  (((P.raw u).name x = ⊥ ∧ ∀ y, ¬P.bad (P.base (view V g) u) y) ∨ ∃ y, P.bad (P.base (view V g) u) y ∧ (P.raw u).name x = (P.raw u).name y) ∧
    ∀ y, P.bad (P.base (view V g) u) y → (P.raw u).name x ≤ (P.raw u).name y

theorem front (run : P.run g) (u : E) (ne : u ≠ P.first) :
    ∃ a, Selects P g u a ∧ ∀ x, Front P g u x ↔ (P.raw u).name x = a := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let B := P.base (view V g) u
  have eq (a) (s : ∀ x, Front P g u x ↔ (P.raw u).name x = a) : Selects P g u a := by
    intro x
    rw [Setup.picked,P.prep_eq run,← s]
    constructor
    · rintro (⟨h,_,m⟩|⟨b,k,h⟩)
      · exact ⟨h,.inl ⟨.inr ⟨_,(P.hit_bad_name h).2,rfl⟩,m ne⟩⟩
      have v : (P.raw u).name x = ↑b := (P.hit_bad_name h).1
      exact ⟨v.symm ▸ h,.inr ⟨_,v,k⟩⟩
    rintro ⟨h,f|⟨b,v,l⟩⟩
    · exact .inl ⟨h,fun t => (ne t).elim,fun _ => f.2⟩
    exact .inr ⟨b,l,v ▸ h⟩
  have same : P.actual (view V g) u = B := by
    unfold Setup.actual
    have j : (fun x => B.member x ∧ (u = P.first → (P.raw u).name x = ↑(zero H) ∨
        ∃ a, P.kept (view V g) a u ∧ (P.raw u).name x = ↑a)) = B.member :=
      funext fun _ => propext (and_iff_left fun h => (ne h).elim)
    rw [j]
  by_cases no : ∃ a v, B.candidate P.D a v
  · obtain ⟨b,_,_,_,l⟩ := (P.table g).first P.h P.D P.adm
    specialize l u
    rw [same] at l
    obtain ⟨⟨_,v,m,rfl⟩,low⟩ := l no
    have name : (P.raw u).name (v ⊥) = b u := (m.2.1 ⊥).2
    have bad : P.bad B (v ⊥) := by
      unfold Setup.bad
      change B.bad P.D ((P.raw u).name (v ⊥)) (v ⊥)
      rw [name]
      exact ⟨v,m,rfl⟩
    have j (x) : Front P g u x ↔ (P.raw u).name x = b u := by
      constructor
      · rintro ⟨s,h⟩
        refine le_antisymm ((h _ bad).trans name.le) ?_
        rcases s with y|⟨y,p,t⟩
        · exact (y.2 _ bad).elim
        rw [t]
        exact low _ y p
      intro h
      exact ⟨.inr ⟨_,bad,h.trans name.symm⟩,fun y p => h.le.trans (low _ y p)⟩
    exact ⟨_,eq _ j,j⟩
  have none (y) : ¬P.bad B y := fun ⟨_,m,_⟩ => no ⟨_,_,m⟩
  have j (x) : Front P g u x ↔ (P.raw u).name x = ⊥ := by
    exact ⟨fun h => (h.1.resolve_right (fun ⟨y,p,_⟩ => none y p)).1,
      fun h => ⟨.inl ⟨h,none⟩,fun y p => (none y p).elim⟩⟩
  exact ⟨_,eq _ j,j⟩

namespace Panel
variable (q : Panel M P g e W) (t : Frame M.toHeadData Γ) {i : X → Num V}
  (w : Var Γ (nat ∘ i)) {x : X → Old V}
  {β : Num V → Label M.toHeadData}
  (idβ : ∀ i x, Front P g (e i) x ↔ (P.raw (e i)).name x = β i)
include q w t idβ

theorem first (v : Var Γ (old ∘ x)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.raw (e (i z))).name (x z) = β (i z)) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  refine Stage.congr (P := fun z => Front P g (e (i z)) (x z)) ?_ fun _ => idβ _ _
  refine (((q.bot t w v).and (t.allObj ?_)).or (t.exObj ?_)).and (t.allObj ?_)
  · intro Y Δ u π m y c
    exact (q.bad u (m.var w) c c).neg
  · intro Y Δ u π m y c
    exact (q.bad u (m.var w) c c).and (q.same u (m.var w) (m.var v) c)
  intro Y Δ u π m y c
  exact (q.bad u (m.var w) c c).imp (q.le u (m.var w) (m.var v) c)
theorem permit {s : X → Old V} {a : X → O M.toHeadData}
    (u : Var Γ (old ∘ s)) (r : Var Γ (mark ∘ a)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => Permit P g (e (i z)) (β (i z)) (TicketSet M.toHeadData (s z)) (a z)) := by
  let H := M.toHeadData
  refine (Stage.ofDef (Def.mem (Term.const H (.old (obj H (zero H)).property)) (r.term H))).and (t.exObj ?_)
  intro Y Δ t₁ π m h l
  refine (Stage.ofDef (R5WFreeze.Safe.issued_def (a := a ∘ π) (g := h) ((m.var r).term H) (l.term H))).and ?_
  refine (Stage.ofDef (R5WFreeze.Safe.on_def H (x := h) (y := fun _ => NatPlus.wObj H) (l.term H)
    (Term.const H (.old H.shared)))).and (t₁.allNum ?_)
  intro Z Θ t₂ ρ k i d
  refine t₂.allObj ?_
  intro W Λ t₃ σ j x c
  let f := m.trans (k.trans j)
  refine (Stage.ofDef (R5WFreeze.Safe.at_def H (g := h ∘ ρ ∘ σ) (j := i ∘ σ) (r := x)
    (((k.trans j).var l).term H) ((j.var d).term H) (c.term H))).imp ?_
  refine Stage.and (t₃.allNum ?_) ((q.hit t₃ (f.var w) c).and ((q.first t₃ (f.var w) idβ c).or (t₃.exOrd ?_)))
  · intro A Φ t₄ τ p v p₁
    refine t₄.allOrd ?_
    intro B Ξ _ υ o b p₂
    refine (Stage.ofDef ?_).imp (Stage.ofDef (Def.mem (p₂.term H) ((((f.trans p).trans o).var r).term H)))
    apply (q.fixed P.A.zero).slot.comp (fun z : B => ((x (τ (υ z)),v (υ z)),b z))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨i,h⟩,rfl⟩⟩,rfl⟩)
    · exact p₂.term H
    · exact (o.var p₁).term H
    obtain rfl : i = old := h
    exact ((p.trans o).var c).term H
  intro A Φ _ τ p b p₁
  exact (Stage.ofDef (Def.mem (p₁.term H) (((f.trans p).var r).term H))).and
    ((q.namedAt ((f.trans p).var w) (p.var c) p₁).and
      (Stage.ofDef (Def.mem (p₁.term H) (((f.trans p).var u).term H))))

theorem witness {a : X → O M.toHeadData} (r : Var Γ (mark ∘ a)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => Witness P g (e (i z)) (β (i z)) (a z)) := by
  let H := M.toHeadData
  refine t.exObj ?_
  intro Y Δ u π m s l
  refine (Stage.ofDef (Def.mem ((m.var r).term H) (l.term H))).and (u.allOrd ?_)
  intro Z Θ v ρ k b f
  exact (Stage.ofDef (Def.mem (f.term H) ((k.var l).term H))).imp
    (q.permit v ((m.trans k).var w) idβ (s := s ∘ ρ) (a := b) (k.var l) f)

omit t w idβ in
theorem picked (run : P.run g) (clock : Stamped C) (f : P.Frozen (view V g))
    (later : ∀ i, e i ≠ P.first)
    (seen : ∀ i, Test M.toHeadData {old} (P.base (view V g) (e i)).member) :
    Stage M.toHeadData (up {nat} old) (W ∘ Prod.fst)
      (fun z => P.picked (view V g) (e z.1) z.2) := by
  let H := M.toHeadData
  choose β sel eq using fun i => front run (e i) (later i)
  have flags (i a) : P.kept (view V g) a (e i) ↔ Witness P g (e i) (β i) a :=
    flag_iff (recurrence run clock f (sel i)) ((q.fixed i).witness (seen i) (β i)) a
  let t := (Frame.single (nums H)).extend (objects H)
  have w := (show Var {nat} (nat (V := V)) from rfl).fst (old (V := V))
  have l := Var.snd {nat (V := V)} (old (V := V))
  refine Stage.congr (P := fun z => P.hit (P.base (view V g) (e z.1))
    ((P.raw (e z.1)).name z.2) z.2 ∧ ((P.raw (e z.1)).name z.2 = β z.1 ∨
      ∃ a : O H, (P.raw (e z.1)).name z.2 = ↑a ∧ P.kept (view V g) a (e z.1))) ?_
    fun z => (sel z.1 z.2).symm
  refine (q.hit t w l).and ((q.first t w eq l).or (t.exOrd ?_))
  intro Y Δ u π m a r
  exact (q.namedAt (m.var w) (m.var l) r).and
    ((q.witness u (m.var w) eq r).congr fun _ => (flags _ _).symm)
end Panel
end R5WEarly
