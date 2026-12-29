import R5WDescentPool

/-! Dependency paths with lengths in the model's own number sort. The highest
position is the source, so deleting the first edge keeps the same graph. -/
set_option autoImplicit false
namespace R5HighCuts
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {E : O H → O H → Prop} {a b c : O H} {D : O H → Prop}
local notation "ι" => OldInduction.old
local notation "ℕₕ" => BareNumbers.numbers H

/-- Only the interval from the terminal at zero through the source is read. -/
def Cell (g : Old V) (i : Num V) (a : O H) := ∀ u, At H g i (obj H u) ↔ u = a

def Path (E : O H → O H → Prop) (a b : O H) :=
  letI := numOrder H
  ∃ (g : Old V) (n : Num V), Cell g n a ∧ Cell g (ℕₕ).zero b ∧
    ∀ i, i < n → ∃ x y, Cell g ((ℕₕ).S i) x ∧ Cell g i y ∧ E x y

def Keep (D : O H → Prop) (E : O H → O H → Prop) (a : O H) :=
  ∀ b, Path E a b → D b

theorem Cell.unique {g : Old V} {i : Num V} (p : Cell g i a) (q : Cell g i b) : a = b :=
  (q _).mp ((p _).mpr rfl)

theorem Path.refl (E : O H → O H → Prop) (a : O H) : Path E a a := by
  obtain ⟨g,k⟩ := NatPlus.singleton H.model (ι H (ℕₕ).zero) (obj H a)
  have l : Cell g (ℕₕ).zero a := fun u => (k _ _).trans
    ((and_iff_right rfl).trans (obj_inj H).eq_iff)
  exact ⟨g,_,l,l,fun i e => ((ℕₕ).zero_min i e).elim⟩

theorem write (g : Old V) (n : Num V) (a : O H) :
    ∃ f : Old V, Cell f n a ∧ ∀ i, i ≠ n → ∀ x : O H, Cell g i x → Cell f i x := by
  let p := Formula.neg (.ex 6 (Graph.pair 0 5 6))
  have m : Matrix false p := .neg (.exists' _ rfl (Pure.pair_matrix _ _ _))
  have fresh : ¬ p.free false 2 := by
    have := Pure.pair_slots 0 5 6 2
    simp only [p,Formula.free,forall_const]
    grind only
  obtain ⟨s,k⟩ := H.model.separate p m fresh (update (fun _ => g) 5 (ι H n)) (fun _ _ => False)
  simp (disch := decide) only [p,Formula.Real,Graph.pair_real,update_self,update_of_ne] at k
  have clear (i y) : At H s i y ↔ At H g i y ∧ i ≠ n := by
    constructor
    · rintro ⟨z,u,q⟩
      obtain ⟨v,t⟩ := (k _).mp u
      exact ⟨⟨z,v,q⟩,fun e => t ⟨y,e ▸ q⟩⟩
    rintro ⟨⟨z,u,q⟩,ne⟩
    exact ⟨z,(k _).mpr ⟨u,fun ⟨_,r⟩ => ne (OldInduction.old_inj H (q.injective r).1)⟩,q⟩
  obtain ⟨f,h⟩ := NatPlus.extend H.model s (ι H n) (obj H a)
  have read (i u) : At H f i (obj H u) ↔
      (At H g i (obj H u) ∧ i ≠ n) ∨ i = n ∧ u = a :=
    (h _ _).trans (or_congr (clear _ _) (and_congr
      (OldInduction.old_inj H).eq_iff (obj_inj H).eq_iff))
  exact ⟨f,fun u => by simp only [read,ne_eq,not_true_eq_false,and_false,true_and,false_or],
    fun i e x t u => by simp only [read,e,ne_eq,not_false_eq_true,and_true,false_and,or_false,t u]⟩

theorem cut (H : HeadData V) (i j : Num V) :
    letI := numOrder H
    i < (BareNumbers.numbers H).S j ↔ i ≤ j := by
  letI := numOrder H
  have h : ¬i < (BareNumbers.numbers H).S j ↔ j < i := (BareNumbers.numbers H).cut j i
  exact not_iff_not.mp (h.trans not_le.symm)

theorem Path.cons (e : E a b) (p : Path E b c) : Path E a c := by
  letI := numOrder H
  obtain ⟨g,n,t,u,d⟩ := p
  obtain ⟨f,l,k⟩ := write g ((ℕₕ).S n) a
  have z : (ℕₕ).zero ≤ n := not_lt.mp ((ℕₕ).zero_min n)
  have m := (cut H n n).mpr le_rfl
  refine ⟨f,_,l,k _ ((cut H _ _).mpr z).ne _ u,?_⟩
  intro i h
  rcases ((cut H _ _).mp h).eq_or_lt with rfl|lt
  · exact ⟨a,b,l,k _ m.ne _ t,e⟩
  obtain ⟨x,y,q,r,v⟩ := d i lt
  have le : (ℕₕ).S i ≤ n := not_lt.mp fun w => lt.not_ge ((cut H _ _).mp w)
  exact ⟨x,y,k _ (le.trans_lt m).ne _ q,k _ h.ne _ r,v⟩

theorem Path.cases (p : Path E a b) : a = b ∨ ∃ c, E a c ∧ Path E c b := by
  letI := numOrder H
  obtain ⟨g,n,t,u,d⟩ := p
  rcases (ℕₕ).pred n with rfl|⟨i,rfl⟩
  · exact .inl (t.unique u)
  obtain ⟨x,y,q,r,v⟩ := d i ((cut H _ _).mpr le_rfl)
  obtain rfl := t.unique q
  exact .inr ⟨y,v,g,i,r,u,fun j h => d j ((cut H _ _).mpr h.le)⟩

theorem equation : Keep D E a ↔ D a ∧ ∀ b, E a b → Keep D E b := by
  constructor
  · intro k
    exact ⟨k _ (.refl _ _),fun _ e y p => k y (p.cons e)⟩
  rintro ⟨h,k⟩ y p
  rcases p.cases with rfl|⟨x,e,t⟩
  · exact h
  exact k x e y t

theorem unique {F G : O H → Prop} (down : ∀ a b, E a b → b < a)
    (f : ∀ a, F a ↔ D a ∧ ∀ b, E a b → F b)
    (g : ∀ a, G a ↔ D a ∧ ∀ b, E a b → G b)
    (small : Def V {mark} (fun a => ¬ (F a ↔ G a))) : F = G := by
  funext a
  apply propext
  by_contra h
  obtain ⟨u,bad,m⟩ := least_ord small ⟨a,h⟩
  apply bad
  rw [f u,g u]
  exact and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun e =>
    not_not.mp (m v (down u v e))

theorem cell_def {g : X → Old V} {i : X → Num V} {a : X → O H}
    (p : Term Γ (fun x => (g x).val)) (q : Term Γ (fun x => (i x).val))
    (t : Term Γ (fun x => mark (a x))) : Def V Γ (fun x => Cell (g x) (i x) (a x)) := by
  refine allOrd ?_
  intro Y Δ π m b r
  exact (at_def H (g := g ∘ π) (j := i ∘ π) (r := obj H ∘ b)
    (m.term p) (m.term q) r).iff (eq_mark (x := b) (y := a ∘ π) r (m.term t))

theorem succ_def {i j : X → Num V} (p : Term Γ (fun x => (i x).val))
    (q : Term Γ (fun x => (j x).val)) : Def V Γ (fun x => (ℕₕ).S (i x) = j x) := by
  apply (HullTriangle.next_def (H := H) (x := HeadClock.cast H ∘ i)
    (y := HeadClock.cast H ∘ j) p q).congr
  intro x
  refine Iff.trans ?_ (((ℕₕ).succ_spec (i x) (j x)).trans eq_comm)
  constructor
  · intro e
    change Check.Succ (part V) (obj H (HeadClock.cast H (i x))) (obj H (HeadClock.cast H (j x)))
    simp only [comp_apply] at e
    rw [← e]
    exact HeadClock.succ H _
  intro e
  exact obj_inj H (Image.ext H.model fun z => (HeadClock.succ H _ z).trans (e z).symm)

theorem existsNum (H : HeadData V) {P : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π → ∀ y : Y → Num V,
      Term Δ (fun z => (y z).val) → Def V Δ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (Map.fst Γ nat) Prod.snd (Term.snd _ _)).ex (numbers H)

theorem succ_cell_def {g : X → Old V} {i : X → Num V} {a : X → O H}
    (p : Term Γ (fun x => (g x).val)) (q : Term Γ (fun x => (i x).val))
    (t : Term Γ (fun x => mark (a x))) : Def V Γ (fun x => Cell (g x) ((ℕₕ).S (i x)) (a x)) := by
  have u : Def V Γ (fun x => ∃ j, (ℕₕ).S (i x) = j ∧ Cell (g x) j (a x)) := by
    refine existsNum H ?_
    intro Y Δ π m j s
    exact (succ_def (H := H) (i := i ∘ π) (j := j) (m.term q) s).and
      (cell_def (g := g ∘ π) (i := j) (a := a ∘ π) (m.term p) s (m.term t))
  exact u.congr (fun _ => by simp)

theorem path_def {R : X → O H → O H → Prop} {a b : X → O H}
    (rel : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π → ∀ u v : Y → O H,
      Term Δ (mark ∘ u) → Term Δ (mark ∘ v) → Def V Δ (fun y => R (π y) (u y) (v y)))
    (p : Term Γ (mark ∘ a)) (q : Term Γ (mark ∘ b)) :
    Def V Γ (fun x => Path (R x) (a x) (b x)) := by
  letI := numOrder H
  refine exOld H ?_
  intro Y Δ π m g s
  refine existsNum H ?_
  intro Z Θ ρ n j t
  refine (cell_def (g := g ∘ ρ) (i := j) (a := a ∘ π ∘ ρ) (n.term s) t
    ((m.trans n).term p)).and ((cell_def (g := g ∘ ρ) (i := fun _ => (ℕₕ).zero)
    (a := b ∘ π ∘ ρ) (n.term s) (Term.const _) ((m.trans n).term q)).and (allNum H ?_))
  intro A Λ σ l i v
  refine (Def.mem v (l.term t)).imp (exOrd ?_)
  intro B Ω τ k u w
  refine exOrd ?_
  intro C Ξ μ h y r
  let d := k.trans h
  let f := n.trans (l.trans d)
  exact (succ_cell_def (g := g ∘ ρ ∘ σ ∘ τ ∘ μ) (i := i ∘ τ ∘ μ) (a := u ∘ μ)
    (f.term s) (d.term v) (h.term w)).and
    ((cell_def (g := g ∘ ρ ∘ σ ∘ τ ∘ μ) (i := i ∘ τ ∘ μ) (a := y)
      (f.term s) (d.term v) r).and (rel _ (m.trans f) (u ∘ μ) y (h.term w) r))

theorem keep_def {R : X → O H → O H → Prop} {T : X → O H → Prop} {a : X → O H}
    (rel : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π → ∀ u v : Y → O H,
      Term Δ (mark ∘ u) → Term Δ (mark ∘ v) → Def V Δ (fun y => R (π y) (u y) (v y)))
    (ok : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π → ∀ u : Y → O H,
      Term Δ (mark ∘ u) → Def V Δ (fun y => T (π y) (u y)))
    (p : Term Γ (mark ∘ a)) : Def V Γ (fun x => Keep (T x) (R x) (a x)) := by
  refine allOrd ?_
  intro Y Δ π m b t
  exact (path_def (R := R ∘ π) (a := a ∘ π) (b := b)
    (fun _ n => rel _ (m.trans n)) (m.term p) t).imp (ok π m b t)

#print axioms equation
#print axioms unique
#print axioms keep_def
end R5HighCuts
