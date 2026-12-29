import R5HighFuseBound

/-! 有限合取的见证需求与极限层。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HullClosure HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : ℕ}

def Approaches (R : Cut H → Cut H → Prop) (δ : Cut H) :=
  ∀ x, x < δ → ∃ u v, x < u ∧ u < v ∧ v < δ ∧ R u v

def Club (P : Cut H → Prop) :=
  ∃ R : Cut H → Cut H → Prop, Def V (up {label} label) (fun z => R z.1 z.2) ∧
    (∀ x, ∃ y, R x y) ∧ (∀ x, Monotone (R x)) ∧
    ∀ δ, (∃ x, x < δ) → Approaches R δ → P δ

namespace Club
variable {P Q : Cut H → Prop}

theorem mono (p : Club P) (h : ∀ δ, P δ → Q δ) : Club Q := by
  obtain ⟨R,d,t,m,g⟩ := p
  exact ⟨R,d,t,m,fun δ e c => h δ (g δ e c)⟩

theorem both (p : Club P) (q : Club Q) : Club (fun δ => P δ ∧ Q δ) := by
  obtain ⟨R,d,t,m,g⟩ := p
  obtain ⟨S,b,u,l,f⟩ := q
  refine ⟨fun x y => R x y ∧ S x y,d.and b,?_,fun x _ _ z v => ⟨m x z v.1,l x z v.2⟩,?_⟩
  · intro x
    obtain ⟨a,h⟩ := t x
    obtain ⟨b,k⟩ := u x
    exact ⟨max a b,m _ (le_max_left ..) h,l _ (le_max_right ..) k⟩
  intro δ e c
  refine ⟨g δ e ?_,f δ e ?_⟩ <;> intro x h <;> obtain ⟨i,j,r,s,v,a,b⟩ := c x h
  · exact ⟨i,j,r,s,v,a⟩
  exact ⟨i,j,r,s,v,b⟩

theorem trivial (H : HeadData V) : Club (fun _ : Cut H => True) := by
  refine ⟨fun _ _ => True,?_,fun x => ⟨x,True.intro⟩,fun _ _ _ _ h => h,fun _ _ _ => True.intro⟩
  exact (Def.eq (Term.const H.omega) (Term.const H.omega)).congr fun _ => by simp

theorem finite {I : Type} [Fintype I] {F : I → Cut H → Prop} (p : ∀ i, Club (F i)) :
    Club (fun δ => ∀ i, F i δ) := by
  classical
  have main (s : Finset I) : Club (fun δ => ∀ i ∈ s, F i δ) := by
    induction s using Finset.induction_on with
    | empty => exact (trivial H).mono (by simp)
    | @insert i s _ ih => exact ((p i).both ih).mono (by simp)
  simpa using main Finset.univ

theorem above (p : Club P) (B : Base H) (s : Cut H) : ∃ δ, s < δ ∧ P δ := by
  obtain ⟨R,d,t,m,g⟩ := p
  have lt : Def V (up {label} label) (fun z : Cut H × Cut H => z.1 < z.2) :=
    Def.mem ((show Term {label} (label (H:=H)) from .inl rfl).fst label) (Term.snd _ _)
  have step (x) : ∃ y, x < y ∧ R x y := by
    obtain ⟨a,b⟩ := t x
    obtain ⟨v,h,l⟩ := (chart H).lim _ (max_lt x.property.2 a.property.2)
    obtain ⟨j,k⟩ := max_lt_iff.mp l
    exact ⟨⟨v,x.property.1.trans j,h⟩,j,m x k.le b⟩
  obtain ⟨δ,e,c⟩ := B.close_cut s _ (lt.and d) step (fun _ _ h => h.1)
  refine ⟨δ,e,g δ ⟨s,e⟩ ?_⟩
  intro x h
  obtain ⟨u,v,j,k,w,_,r⟩ := c x h
  exact ⟨u,v,j,k,w,r⟩
end Club

namespace Base
variable (B : Base H) {δ : Cut H} {R : Cut H → Cut H → Prop}

theorem before (ne : ∃ s, s < δ) (c : Approaches R δ) {x : Old V}
    (m : Mem (part V) x (B.level δ)) : ∃ u, u < δ ∧ Mem (part V) x (B.level u) := by
  obtain ⟨s,l⟩ := ne
  have more (z) (h : Mem (part V) z (obj H (idx δ))) :
      ∃ u, u < δ ∧ Mem (part V) z (obj H (idx u)) := by
    obtain ⟨i,a,rfl⟩ := (old_mem H _ _).mp h
    let y : Cut H := ⟨max s.val i.val,lt_of_lt_of_le s.property.1 (le_max_left ..),
      max_lt s.property.2 i.property⟩
    obtain ⟨u,v,j,k,w,_⟩ := c y (max_lt (show s.val < δ.val from l) a)
    exact ⟨u,k.trans w,lt_of_le_of_lt (le_max_right s.val i.val) (show y.val < u.val from j)⟩
  have lim : ¬Levels.Vacant (part V) (obj H (idx δ)) ∧ ¬ ∃ j, Levels.Before (part V) j (obj H (idx δ)) := by
    refine ⟨fun v => v (obj H (idx s)) l,?_⟩
    rintro ⟨i,h,f⟩
    obtain ⟨u,a,b⟩ := more i h
    rcases f (obj H (idx u)) a with p|e
    · exact irreflexive H i.val ((ord H (idx δ)).2 _ h _ p _ b)
    exact irreflexive H i.val (e ▸ b)
  obtain ⟨_,_,j,g,b,r,row⟩ := early_spec H B.vl (idx δ)
  obtain ⟨i,h,a,d,t,y,z⟩ := ((r.2.2.2.1 _ _ _ _ row).2.2.2.2.1 lim x).mp m
  obtain ⟨u,w,k⟩ := more i h
  obtain ⟨i,_,rfl⟩ := (old_mem H i _).mp h
  refine ⟨u,w,B.nested (i := i) k ?_⟩
  rw [early_eq H B.vl (i := i) (a := a) (d := d) (t := t) ⟨j,g,b,r,y⟩]
  exact z

theorem beforeVec (ne : ∃ s, s < δ) (c : Approaches R δ) {σ : Vec V n}
    (m : Within (B.level δ) σ) : ∃ u, u < δ ∧ Within (B.level u) σ := by
  have step (s : Finset (Fin n)) :
      ∃ u, u < δ ∧ ∀ i ∈ s, Mem (part V) (σ i) (B.level u) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,ne.choose_spec,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,l,r⟩ := ih
      obtain ⟨y,k,t⟩ := B.before ne c (m i)
      refine ⟨_,max_lt l k,fun j a => ?_⟩
      rcases Finset.mem_insert.mp a with rfl|b
      · exact B.mono (le_max_right ..) t
      exact B.mono (le_max_left ..) (r j b)
  simpa only [Finset.mem_univ,forall_const] using step Finset.univ

abbrev Test (V : ℕ → U → U → Prop) (P : Vec V n → Old V → Prop) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} {s : Y → Vec V n} {x : Y → Old V},
    Terms Δ s → Term Δ (old ∘ x) → Def V Δ (fun y => P (s y) (x y))

theorem witness {P : Vec V n → Old V → Prop} (p : Test V P) :
    Club (fun δ => ∀ s, Within (B.level δ) s → (∃ x, P s x) →
      ∃ x, Mem (part V) x (B.level δ) ∧ P s x) := by
  let Q := fun s q => (∃ x, P s x) → ∃ x, Mem (part V) x (B.level q) ∧ P s x
  have d : Query H Q := by
    intro Y Δ s q t v
    refine Def.imp (exOld H ?_) (exOld H ?_)
    · intro Z Θ π l x u
      exact p (s := s ∘ π) (x := x) (fun i => l.term (t i)) u
    intro Z Θ π l x u
    exact (B.inside (q := q ∘ π) u (l.term v)).and
      (p (s := s ∘ π) (x := x) (fun i => l.term (t i)) u)
  have monoQ (s) : Monotone (Q s) := by
    intro i j l h e
    obtain ⟨x,a,b⟩ := h e
    exact ⟨x,B.mono l a,b⟩
  let F := fun i j => ∀ s, Within (B.level i) s → Q s j
  have defn : Def V (up {label} label) (fun z => F z.1 z.2) := by
    refine allVec H ?_
    intro Y Δ π w s u
    refine Def.imp (Def.finite H.omega ?_) (d (q := Prod.snd ∘ π) u (w.term (Term.snd _ _)))
    intro i
    exact B.inside (q := Prod.fst ∘ π) (u i)
      (w.term ((show Term {label} (label (H:=H)) from .inl rfl).fst label))
  have total (i) : ∃ j, F i j := by
    refine B.uniform (B.level i) Q d ?_ monoQ
    intro s _
    by_cases e : ∃ x, P s x
    · obtain ⟨x,h⟩ := e
      obtain ⟨j,m⟩ := B.above x
      exact ⟨j,fun _ => ⟨x,m,h⟩⟩
    exact ⟨i,fun w => (e w).elim⟩
  refine ⟨F,defn,total,fun _ _ _ l h s m => monoQ s l (h s m),?_⟩
  intro δ ne c s m
  obtain ⟨i,l,r⟩ := B.beforeVec ne c m
  obtain ⟨u,v,a,_,b,h⟩ := c i l
  exact monoQ s b.le (h s (fun j => B.mono a.le (r j)))
end Base
end R5HighFuse
