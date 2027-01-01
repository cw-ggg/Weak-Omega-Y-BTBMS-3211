import R5ZHZYScanRead
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}
open R5WRegister R5WLogic R5WPool R5WFreeze
namespace Plan
variable {X : Type} {Γ : Set (X → U)} {C : Events V E}

structure Uniform (C : Events V E) (Γ : Set (X → U)) (W : X → E → Row H) : Prop where
  keep : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
    ∀ (e : Y → E) (a : Y → O H), Term Δ (C.code ∘ e) → Term Δ (mark ∘ a) →
      Def V Δ (fun z => (W (π z) (e z)).keep (a z))
  take : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
    ∀ (e : Y → E) (x : Y → Old V), Term Δ (C.code ∘ e) → Term Δ (old ∘ x) →
      Def V Δ (fun z => (W (π z) (e z)).take (x z))

variable {W : X → E → Row H}

theorem Uniform.pull (vis : Uniform C Γ W) {Y : Type} {Δ : Set (Y → U)}
    {π : Y → X} (m : Map Δ Γ π) : Uniform C Δ (W ∘ π) :=
  ⟨fun ρ n => vis.keep (π ∘ ρ) (m.trans n),fun ρ n => vis.take (π ∘ ρ) (m.trans n)⟩

theorem uniform {w : E → Row H} (vis : Visible C w) : Uniform C Γ (fun _ => w) := by
  constructor
  · intro Y Δ π k e a u v
    apply vis.keep.comp (fun z => (e z,a z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact v
    obtain rfl : j = C.code := hj
    exact u
  intro Y Δ π k e x u v
  apply vis.take.comp (fun z => (e z,x z))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact v
  obtain rfl : j = C.code := hj
  exact u

variable {P : Plan H A E K S} {e : X → E} {x : X → Old V} {a b : X → O H}
  (data : TableData C P.raw) (vis : Uniform C Γ W) (names : BareRun.Named H)
  (adm : letI := numOrder H; letI := numBot (H := H) P.h; P.D.admissible = Admissible H)


theorem first_def (u : Term Γ (C.code ∘ e)) : Def V Γ (fun z => e z = P.first) :=
  (C.le (g := e) (h := fun _ => P.first) u (Term.const _)).congr fun _ =>
    ⟨fun t => le_antisymm t (P.bottom _),Eq.le⟩

include data vis

theorem field (u : Term Γ (C.code ∘ e)) : Field Γ (fun z => P.base (W z) (e z)) := by
  have r : Field {C.code} P.raw := ⟨data.member,data.label,data.less⟩
  have t := r.comp e (show Map Γ {C.code} e by rintro _ rfl;exact u)
  refine ⟨(((first_def (P := P) (C := C) u).fst old).imp t.mem).and (Def.all (S := fun z : (X × Old V) × E =>
    z.2 < e z.1.1 → (W z.1.1 z.2).take z.1.2) ?_ C.cover),t.label,t.less⟩
  have l := (C.le (g := fun z : (X × Old V) × E => e z.1.1) (h := Prod.snd)
    ((u.fst old).fst C.code) (Term.snd _ _)).neg.congr fun _ => not_le
  exact l.imp (vis.take (Prod.fst ∘ Prod.fst) ((Map.fst Γ old).trans (Map.fst _ C.code))
    Prod.snd (Prod.snd ∘ Prod.fst) (Term.snd _ _) ((Term.snd _ _).fst _))

include names adm

theorem hit_def (u : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x)) (l : Term Γ (mark ∘ a)) :
    Def V Γ (fun z => P.hit (W z) (e z) (a z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  exact (field data vis u).hit names P.h P.p (x := x) (a := fun z => (↑(a z) : Label H))
    v (old_tag (a := a) l) P.D adm

theorem init_def (u : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x)) :
    Def V Γ (fun z => P.initial (W z) (e z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have f := field data vis u
  have q := f.name v
  have b := first_def (P := P) (C := C) u
  have m : Def V Γ (fun z => ∀ y, (P.base (W z) (e z)).bad P.D ((P.raw (e z)).name y) y →
      (P.raw (e z)).name (x z) ≤ (P.raw (e z)).name y) := by
    refine allOld H ?_
    intro Y Δ π j y t
    have r := f.comp π j
    have l := r.name t
    exact (r.bad P.h t l P.D adm).imp ((tag_lt (a := fun z => (P.raw (e (π z))).name (y z))
      (b := fun z => (P.raw (e (π z))).name (x (π z))) l (q.comp π j)).neg.congr fun _ => not_lt)
  have zeroDef := ((Eval.of_term mark_inj (Term.const (mark (tag (↑(zero H) : Label H)))) :
      Eval V Γ mark (fun _ => tag (↑(zero H) : Label H))).bind (bounded H) q).congr
      fun z => (strict_tag H).injective.eq_iff (a := (P.raw (e z)).name (x z)) (b := ↑(zero H))
  refine ((f.hit names P.h P.p v q P.D adm).and ((b.imp zeroDef).and (b.neg.imp m))).congr ?_
  intro z
  constructor
  · rintro ⟨h,t,k⟩
    refine ⟨_,?_,h⟩
    split
    · exact t ‹_›
    refine ⟨⟨_,hit_bad P.h P.p _ _ _ P.D h⟩,?_⟩
    rintro a y ⟨d,c,rfl⟩
    have eq : (P.raw (e z)).name (d ⊥) = a := (c.2.1 ⊥).2
    rw [← eq]
    exact k ‹_› _ (eq.symm ▸ (show (P.base (W z) (e z)).bad P.D a (d ⊥) from ⟨_,c,rfl⟩))
  rintro ⟨a,l,h⟩
  obtain ⟨d,c,t⟩ := hit_bad P.h P.p _ _ _ P.D h
  have eq : (P.raw (e z)).name (x z) = a := t ▸ (c.2.1 ⊥).2
  rw [eq]
  refine ⟨?_,fun g => by simpa [g] using l,fun g y r => ?_⟩
  · exact eq.symm ▸ h
  rw [if_neg g] at l
  exact l.2 _ _ r

theorem ok_def (u : Term Γ (C.code ∘ e)) (v : Term Γ (mark ∘ a)) :
    Def V Γ (fun z => P.localOK (W z) (e z) (a z)) := by
  have l := (C.le (g := e ∘ Prod.fst) (h := Prod.snd)
    (u.fst C.code) (Term.snd _ _)).neg.congr fun _ => not_le
  have b := vis.keep Prod.fst (Map.fst Γ C.code) Prod.snd (a ∘ Prod.fst) (Term.snd _ _) (v.fst C.code)
  refine (lt_mark (x := fun _ => zero H) (y := a) (Term.const _) v).and
    (((l.imp b).all C.cover).and (exOld H ?_))
  intro Y Δ π j g r
  refine (issued_def (a := a ∘ π) (g := g) (j.term v) r).and
    ((HullCatalog.on_def H (x := g) (y := fun _ => NatPlus.wObj H) r (Term.const _)).and (allOld H ?_))
  intro Z Θ ρ k x t
  let h := j.trans k
  have mom : Def V Θ (fun z => Mother H (g (ρ z)) (x z)) := by
    refine exN H ?_
    intro B Λ σ w i q
    exact at_def H (g := g ∘ ρ ∘ σ) (j := i) (r := x ∘ σ) ((k.trans w).term r) q (w.term t)
  have s := (field data vis u).comp (π ∘ ρ) h
  refine mom.imp ((tag_lt (a := fun z => (P.raw (e (π (ρ z)))).name (x z))
    (b := fun z => (↑(a (π (ρ z))) : Label H)) (s.name t) (old_tag (h.term v))).and
    ((allNum H ?_).and ((init_def data (vis.pull h) names adm (e := e ∘ π ∘ ρ) (h.term u) t).or (exOrd ?_))))
  · intro B Λ σ w i q
    refine allOrd ?_
    intro D Ψ τ p o l
    exact (P.slots.read (r := x ∘ σ ∘ τ) (n := i ∘ τ) (a := o) ((w.trans p).term t) (p.term q) l).imp
      (lt_mark (x := o) (y := a ∘ π ∘ ρ ∘ σ ∘ τ) l ((h.trans (w.trans p)).term v))
  intro B Λ σ w o l
  exact hit_def data (vis.pull (h.trans w)) names adm (e := e ∘ π ∘ ρ ∘ σ) (x := x ∘ σ) (a := o)
    ((h.trans w).term u) (w.term t) l

theorem dep_def (u : Term Γ (C.code ∘ e)) (v : Term Γ (mark ∘ a)) (l : Term Γ (mark ∘ b)) :
    Def V Γ (fun z => P.depends (W z) (e z) (a z) (b z)) := by
  refine (lt_mark (x := b) (y := a) l v).and (exOld H ?_)
  intro Y Δ π j g r
  refine exOld H ?_
  intro Z Θ ρ k x t
  let h := j.trans k
  have mom : Def V Θ (fun z => Mother H (g (ρ z)) (x z)) := by
    refine exN H ?_
    intro B Λ σ w i q
    exact at_def H (g := g ∘ ρ ∘ σ) (j := i) (r := x ∘ σ) ((k.trans w).term r) q (w.term t)
  exact (issued_def (a := a ∘ π ∘ ρ) (g := g ∘ ρ) (h.term v) (k.term r)).and
    (mom.and ((init_def data (vis.pull h) names adm (e := e ∘ π ∘ ρ) (h.term u) t).neg.and
      (hit_def data (vis.pull h) names adm (e := e ∘ π ∘ ρ) (a := b ∘ π ∘ ρ) (h.term u) t (h.term l))))

theorem flag_def (u : Term Γ (C.code ∘ e)) (v : Term Γ (mark ∘ a)) :
    Def V Γ (fun z => P.flags (W z) (e z) (a z)) := by
  let R := fun z => backwards (P.localOK (W z) (e z)) (P.depends (W z) (e z))
  have s : Rule.Low (up Γ (nat (V := V))) (R ∘ Prod.fst) := by
    constructor
    · refine exOrd ?_
      intro Y Δ π j b l
      exact (eq_old_def (x := obj H ∘ b) (y := Prod.snd ∘ π) l (j.term (Term.snd _ _))).and
        (ok_def data (vis.pull (((Map.fst Γ nat).trans (Map.fst _ old)).trans j)) names adm (e := e ∘ Prod.fst ∘ Prod.fst ∘ π) (a := b) (j.term ((u.fst nat).fst _)) l).neg
    refine exOrd ?_
    intro Y Δ π j b l
    refine exOrd ?_
    intro Z Θ ρ k f t
    let h := j.trans k
    exact (eq_old_def (x := obj H ∘ b ∘ ρ) (y := Prod.snd ∘ π ∘ ρ) (k.term l) (h.term (Term.snd _ _))).and
      ((eq_old_def (x := obj H ∘ f) (y := Prod.snd ∘ Prod.fst ∘ π ∘ ρ) t
        (h.term ((Term.snd _ _).fst _))).and
        (dep_def data (vis.pull ((((Map.fst Γ nat).trans (Map.fst _ old)).trans (Map.fst _ old)).trans h)) names adm (e := e ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ π ∘ ρ) (a := b ∘ ρ) (b := f)
          (h.term (((u.fst nat).fst _).fst _)) (k.term l) t))
  exact ((Rule.low s names P.h (i := Prod.snd) (y := obj H ∘ a ∘ Prod.fst)
    (Term.snd _ _) (v.fst nat)).ex (numbers H)).neg

omit vis in
theorem next_visible {w : E → Row H} (q : Visible C w) : Visible C (P.next w) := by
  have t : Term {C.code} C.code := .inl rfl
  refine ⟨flag_def data (uniform q) names adm (e := Prod.fst) (a := Prod.snd) (t.fst _) (Term.snd _ _),?_⟩
  refine (init_def data (uniform q) names adm (e := Prod.fst) (x := Prod.snd) (t.fst _) (Term.snd _ _)).or (exOrd ?_)
  intro Y Δ π j a l
  exact (flag_def data (uniform q) names adm (e := Prod.fst ∘ π) (a := a) (j.term (t.fst _)) l).and
    (hit_def data (uniform q) names adm (e := Prod.fst ∘ π) (a := a) (x := Prod.snd ∘ π)
      (j.term (t.fst _)) (j.term (Term.snd _ _)) l)
end Plan
end
end R5ZHZYScan
