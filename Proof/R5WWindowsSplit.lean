import R5WSampleJoint

/-! 只删去在两个方向上均能无限严格增长的分歧。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WChoose R5WLogic R5WRegister R5WSample
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  {s u x y : X → Old V}

/-- 反向书写，较大的集合在左。 -/
def Grow (v x : Old V) := Sub x v ∧ ¬ Sub v x

def Live (s : Old V) (P : Old V → Prop) :=
  ∃ z : Old V, (∃ x, Mem (part V) x z) ∧ ∀ x, Mem (part V) x z →
    Mem (part V) x s ∧ P x ∧ ∃ v, Mem (part V) v z ∧ Grow v x

def Fork (s y : Old V) := Live s (fun x => Mem (part V) y x) ∧ Live s (fun x => ¬ Mem (part V) y x)

def Split (b w u s : Old V) := Sub s w ∧ ∃ y, Mem (part V) y b ∧ Fork s y ∧
  ∀ x, Mem (part V) x u ↔ Mem (part V) x s ∧ ¬ Mem (part V) y x

theorem sub_test (p : Term H Γ (old ∘ s)) (q : Term H Γ (old ∘ u)) :
    Def H Γ (fun z => Sub (s z) (u z)) := by
  refine R5WFreeze.Safe.allOld H ?_
  intro Y Δ π m v a
  exact (Def.mem a (m.term p)).imp (Def.mem a (m.term q))

theorem grow_test (p : Term H Γ (old ∘ s)) (q : Term H Γ (old ∘ u)) :
    Def H Γ (fun z => Grow (s z) (u z)) :=
  (sub_test (s := u) (u := s) q p).and (sub_test (s := s) (u := u) p q).neg

theorem live_test (p : Term H Γ (old ∘ s)) (q : Term H Γ (old ∘ y)) (v : Prop → Prop)
    (h : ∀ {Z : Type} {Θ : Set (Z → U)} {f : Z → Prop}, Def H Θ f → Def H Θ (v ∘ f)) :
    Def H Γ (fun z => Live (s z) (fun x => v (Mem (part V) (y z) x))) := by
  refine R5WFreeze.Safe.exOld H ?_
  intro Y Δ π m w a
  refine (R5WFreeze.Safe.exOld H ?_).and (R5WFreeze.Safe.allOld H ?_)
  · intro Z Θ ρ l x c
    exact Def.mem c (l.term a)
  intro Z Θ ρ l x c
  refine (Def.mem c (l.term a)).imp ((Def.mem c ((m.trans l).term p)).and
    ((h (Def.mem ((m.trans l).term q) c)).and (R5WFreeze.Safe.exOld H ?_)))
  intro W Λ σ j r k
  exact (Def.mem k ((l.trans j).term a)).and (grow_test (s := r) (u := x ∘ σ) k (j.term c))

theorem split_test (H : HeadData V) (b w : Old V) :
    Def H (up {old} old) (fun z => Split b w z.1 z.2) := by
  have a : Term H {old} (old (V := V)) := .inl rfl
  have d := Term.snd H {old (V := V)} (old (V := V))
  refine (sub_test (s := Prod.snd) (u := fun _ => w) d (.const H (.old w.property))).and
    (R5WFreeze.Safe.exOld H ?_)
  intro Y Δ π m y p
  refine (Def.mem p (.const H (.old b.property))).and (Def.and ?_ (R5WFreeze.Safe.allOld H ?_))
  · exact (live_test (s := Prod.snd ∘ π) (y := y) (m.term d) p id (fun r => r)).and
      (live_test (s := Prod.snd ∘ π) (y := y) (m.term d) p Not (fun r => r.neg))
  intro Z Θ ρ l x c
  exact (Def.mem c ((m.trans l).term (a.fst old))).iff
    ((Def.mem c ((m.trans l).term d)).and (Def.mem (l.term p) c).neg)

theorem split_prune {b w u s : Old V} (r : Split b w u s) : Prune w u s := by
  obtain ⟨sub,y,_,⟨⟨z,⟨x,m⟩,e⟩,_⟩,q⟩ := r
  exact ⟨sub,y,⟨x,(e x m).1,(e x m).2.1⟩,q⟩

theorem of_prune {w : Old V} (a : MinimalOnSets (Prune w)) (b : Old V) :
    MinimalOnSets (Split b w) := by
  intro s ne
  obtain ⟨x,m,h⟩ := a s ne
  exact ⟨x,m,fun y l r => h _ l (split_prune r)⟩

/-- 只需一条旧良序链与每个可不断严格延长的旧子族相交。 -/
theorem of_spine {b w c : Old V} (H : HeadData V) (chain : Chain c)
    (meet : ∀ z, Sub z w → (∃ x, Mem (part V) x z) →
      (∀ x, Mem (part V) x z → ∃ v, Mem (part V) v z ∧ Grow v x) →
      ∃ x, Mem (part V) x z ∧ Mem (part V) x c) : MinimalOnSets (Split b w) := by
  intro a ne
  by_contra fail
  push Not at fail
  let lost := fun x => ∃ s u, Mem (part V) s a ∧ Mem (part V) u a ∧
    Split b w u s ∧ Mem (part V) x s ∧ ¬ Mem (part V) x u
  have d : Def H {old} lost := by
    have i : Term H {old} (old (V := V)) := .inl rfl
    refine R5WFreeze.Safe.exOld H ?_
    intro X Γ π m s p
    refine R5WFreeze.Safe.exOld H ?_
    intro Y Δ ρ l u r
    have v := (m.trans l).term i
    refine (Def.mem (l.term p) (.const H (.old a.property))).and
      ((Def.mem r (.const H (.old a.property))).and (Def.and ?_
        ((Def.mem v (l.term p)).and (Def.mem v r).neg)))
    apply (split_test H b w).comp (fun z => (u z,s (ρ z)))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact l.term p
    obtain rfl : j = old := hj
    exact r
  obtain ⟨u,t⟩ := R5WFreeze.Safe.slice d c
  obtain ⟨e,v⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => c) 6 u) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at v
  have eq (x) : Mem (part V) x e ↔ Mem (part V) x c ∧ lost x := (v x).trans (and_congr_right (t x))
  have some (s) (h : Mem (part V) s a) : ∃ x, Mem (part V) x e ∧ Mem (part V) x s := by
    obtain ⟨u,mu,r⟩ := fail s h
    obtain ⟨y,_,⟨⟨z,nz,wz⟩,_⟩,j⟩ := r.2
    obtain ⟨x,m,l⟩ := meet z (fun v m => r.1 _ (wz v m).1) nz (fun v m => (wz v m).2.2)
    exact ⟨x,(eq _).mpr ⟨l,s,u,h,mu,r,(wz x m).1,fun k => ((j x).mp k).2 (wz x m).2.1⟩,(wz x m).1⟩
  obtain ⟨s,l⟩ := ne
  obtain ⟨x,mx,_⟩ := some s l
  obtain ⟨y,my,minimal⟩ := chain e (fun _ h => ((eq _).mp h).1) ⟨x,mx⟩
  obtain ⟨_,s,z,_,mz,⟨_,i,_,_,f⟩,ys,yz⟩ := (eq _).mp my
  obtain ⟨j,mj,jz⟩ := some z mz
  exact yz ((f _).mpr ⟨ys,fun iy => ((f _).mp jz).2 (minimal _ mj _ iy)⟩)
end R5WWindows
