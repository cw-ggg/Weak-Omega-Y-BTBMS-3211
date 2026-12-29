import R5HighFuseBox

/-! 阶段关系在有界可定义的非空类上取最小。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HeadClock HullTriangle
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {k n : ℕ}

def Legal (a : Old V) (s : Vec V k) := Within a s ∧ ∀ i, Head.Ord (part V) (s i)

def Prev (s t : Vec V k) := ∃ i, (∀ j, j < i → s j = t j) ∧ Mem (part V) (s i) (t i)

theorem Prev.trans {s t u : Vec V k} {a : Old V} (h : Prev s t) (g : Prev t u)
    (v : Legal a u) : Prev s u := by
  obtain ⟨i,p,m⟩ := h
  obtain ⟨j,q,l⟩ := g
  rcases lt_trichotomy i j with e|rfl|e
  · exact ⟨i,fun r d => (p r d).trans (q r (d.trans e)),q i e ▸ m⟩
  · exact ⟨i,fun r d => (p r d).trans (q r d),(v.2 i).1 _ l _ m⟩
  exact ⟨j,fun r d => (p r (d.trans e)).trans (q r d),by rw [p _ e]; exact l⟩

theorem constPure (a : Old V) (P : Prop) : PureDef (part V) Γ (fun _ => P) := by
  have q := PureDef.eq (V := part V) (Γ := Γ) (Term.const a) (Term.const a)
  by_cases p : P
  · exact q.congr fun _ => iff_of_true rfl p
  exact q.neg.congr fun _ => iff_of_false (fun e => e rfl) p

theorem within_def (a : Old V) {s : X → Vec V k} (u : Args Γ s) :
    PureDef (part V) Γ (fun z => Within a (s z)) :=
  PureDef.finite a (fun i => PureDef.mem (u i) (Term.const _))

theorem trans_def (a : Old V) {x : X → Old V} (u : Term Γ x) :
    PureDef (part V) Γ (fun z => Head.Trans (part V) (x z)) := by
  refine PureDef.all a ?_
  intro Y Δ π w y b
  refine (PureDef.mem b (w.term u)).imp (PureDef.all a ?_)
  intro Z Θ ρ l z c
  exact (PureDef.mem c (l.term b)).imp (PureDef.mem c ((w.trans l).term u))

theorem legal_def (a : Old V) {s : X → Vec V k} (u : Args Γ s) :
    PureDef (part V) Γ (fun z => Legal a (s z)) := by
  refine (within_def a u).and (PureDef.finite a ?_)
  intro i
  refine (trans_def a (u i)).and (PureDef.all a ?_)
  intro Y Δ π w y b
  exact (PureDef.mem b (w.term (u i))).imp (trans_def a b)

theorem prev_def (a : Old V) {s t : X → Vec V k} (u : Args Γ s) (v : Args Γ t) :
    PureDef (part V) Γ (fun z => Prev (s z) (t z)) := by
  refine PureDef.any a ?_
  intro i
  exact (PureDef.finite a (fun j => (constPure a (j < i)).imp ((PureDef.eq (u j) (v j))))).and
    (PureDef.mem (u i) (v i))

abbrev Pred (V : ℕ → U → U → Prop) (P : Vec V k → Prop) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} {s : Y → Vec V k}, Terms Δ s → Def V Δ (fun y => P (s y))

include H in
theorem minVec {P : Vec V k → Prop} (p : Pred V P)
    (legal : ∀ s, P s → ∀ i, Head.Ord (part V) (s i)) (ne : ∃ s, P s) :
    ∃ s, P s ∧ ∀ t, Prev t s → ¬ P t := by
  induction k with
  | zero =>
    obtain ⟨x,h⟩ := ne
    exact ⟨x,h,fun _ d => d.choose.elim0⟩
  | succ k ih =>
    let Q := fun i : O H => ∃ t : Vec V k, P (Fin.cons (obj H i) t)
    have d : Def V {mark} Q := by
      let q : Term {mark} (mark (H:=H)) := .inl rfl
      have f : Def V {mark} (fun i => ∀ t : Vec V k, ¬ P (Fin.cons (obj H i) t)) := by
        refine allVec H ?_
        intro Y Δ π w s u
        exact (p (terms_cons (x := obj H ∘ π) (w.term q) u)).neg
      exact f.neg.congr fun _ => by simp [Q]
    obtain ⟨s,h⟩ := ne
    have e : Q (asOrd H (s 0) (legal s h 0)) := by
      refine ⟨Fin.tail s,?_⟩
      change P (Fin.cons (s 0) (Fin.tail s))
      simpa using h
    obtain ⟨i,⟨v,m⟩,l⟩ := least_ord d ⟨_,e⟩
    let F := fun t : Vec V k => P (Fin.cons (obj H i) t)
    have r : Pred V F := fun {_ _ _} u => p (terms_cons (x := fun _ => obj H i) (Term.const _) u)
    obtain ⟨t,c,b⟩ := ih r (fun _ a j => by simpa using legal _ a j.succ) ⟨v,m⟩
    refine ⟨_,c,?_⟩
    rintro w ⟨j,o,z⟩ f
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at z
      refine l (asOrd H (w 0) (legal _ f 0)) z ⟨Fin.tail w,?_⟩
      change P (Fin.cons (w 0) (Fin.tail w))
      simpa using f
    | succ j =>
      have e : w 0 = obj H i := by simpa using o 0 (Fin.succ_pos j)
      apply b (Fin.tail w) ⟨j,fun u a => by simpa [Fin.tail] using o u.succ (Fin.succ_lt_succ_iff.mpr a),
        by simpa [Fin.tail] using z⟩
      simpa [F,← e] using f
end R5HighFuse
