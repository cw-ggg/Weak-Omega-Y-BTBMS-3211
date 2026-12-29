import R5HighAuxStore

/-! 所有已读出的行作为完整外表，再译任意带表旧部公式到有界式。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap Function
open Aux (Keys)
open Thin Reduct HeadClock.OldDef
variable {K r : ℕ} {B : Base}

def Names (B : Base) (u : Keys K (Obj B)) (x z w : Obj B) :=
  ∃ t, digits B t = u ∧ address B t x z = w

theorem names_def {X : Base → Type} {Γ : Ctx X} {u : ∀ B, X B → Keys K (Obj B)}
    {x z w : Var X} (a : ∀ i, Term Γ (fun B y => u B y i))
    (b : Term Γ x) (c : Term Γ z) (e : Term Γ w) :
    Def Γ (fun B y => Names B (u B y) (x B y) (z B y) (w B y)) := by
  change Def Γ (fun B y => ∃ v : Keys K (Ord B),
    digits B (toLex v) = u B y ∧ address B (toLex v) (x B y) (z B y) = w B y)
  apply HeadClock.NameCode.existsVec
  intro Y Δ π m v l
  apply Def.and
  · refine (Def.finite (p:=fun i B y => ordObj B (v B y i) = u B (π B y) i)
      (fun i => Def.eq (l i) (m (a i)))).congr ?_
    exact fun _ _ => funext_iff.symm
  exact (Aux.Script.bundle_graph (u:=fun B y => sums B (toLex (v B y)))
    (fun i => fold_graph (d:=v) (fun j => (l j).graph) (i.val+1))
    (HeadClock.NameCode.pair_graph (m b).graph (m c).graph)).eq (m e).graph

variable {X : Type} {Γ : Set (X → B.U)} {T : Obj B → Oracle K r B}

theorem names_bound {u : X → Keys K (Obj B)} {x z w : X → Obj B}
    (a : ∀ i, BoundedDef.Term Γ (fun y => (u y i).val))
    (b : BoundedDef.Term Γ (fun y => (x y).val))
    (c : BoundedDef.Term Γ (fun y => (z y).val))
    (e : BoundedDef.Term Γ (fun y => (w y).val)) :
    BoundedDef.Def B.V Γ (fun y => Names B (u y) (x y) (z y) (w y)) := by
  let Y := fun B => Keys K (Obj B) × Obj B × Obj B × Obj B
  let Δ := HeadClock.NameCode.scope (X:=Y) B Γ (fun y => (u y,x y,z y,w y))
  exact HeadClock.NameCode.applyAt (names_def (Γ:=Δ) (u:=fun _ y => y.1)
    (x:=fun _ y => y.2.1) (z:=fun _ y => y.2.2.1) (w:=fun _ y => y.2.2.2) a b c e)

theorem Stored.bounded (s : Stored B T) (i : Fin r)
    {u : X → Keys K (Obj B)} {x z : X → Obj B}
    (a : ∀ i, BoundedDef.Term Γ (fun y => (u y i).val))
    (b : BoundedDef.Term Γ (fun y => (x y).val))
    (c : BoundedDef.Term Γ (fun y => (z y).val)) :
    BoundedDef.Def B.V Γ (fun y => ∃ t, digits B t = u y ∧ T (z y) i t (x y)) := by
  obtain ⟨w,l⟩ := s i
  let f := fun z : Obj B => z.val
  have h : BoundedDef.Def B.V (BoundedDef.up Γ f) (fun y =>
      Names B (u y.1) (x y.1) (z y.1) y.2 ∧ Mem B.V y.2.val w) :=
    (names_bound (B:=B) (u:=u ∘ Prod.fst) (x:=x ∘ Prod.fst) (z:=z ∘ Prod.fst)
      (w:=Prod.snd) (fun i => (a i).fst _) (b.fst _) (c.fst _) (BoundedDef.Term.snd Γ f)).and
      (BoundedDef.Def.mem (BoundedDef.Term.snd Γ f) (BoundedDef.Term.const w))
  refine (h.ex (BoundedDef.olds B.H)).congr ?_
  intro y
  constructor
  · rintro ⟨_,⟨t,g,e⟩,p⟩
    dsimp only at e p
    rw [← e] at p
    exact ⟨t,g,(l _ _ _).mp p⟩
  rintro ⟨t,g,p⟩
  exact ⟨_,⟨t,g,rfl⟩,(l _ _ _).mpr p⟩

theorem Code.bounded (p : Code K r) (s : Stored B T) {v : X → ℕ → Obj B} {z : X → Obj B}
    (a : ∀ i, BoundedDef.Term Γ (fun y => (v y i).val))
    (c : BoundedDef.Term Γ (fun y => (z y).val)) :
    BoundedDef.Def B.V Γ (fun y => p.eval (T (z y)) (v y)) := by
  induction p generalizing X with
  | basic p m e => exact BoundedDef.Def.head B.H m (fun i y => v y (e i)) (fun _ => a _)
  | read i u x =>
    exact s.bounded (u:=fun y => v y ∘ u) (x:=fun y => v y x) (z:=z) i
      (fun j => a (u j)) (a x) c
  | neg _ ih => exact (ih a c).neg
  | both _ _ ih jh => exact (ih a c).and (jh a c)
  | ex _ ih =>
    let f := fun z : Obj B => z.val
    have h := ih (Γ:=BoundedDef.up Γ f) (z:=z ∘ Prod.fst)
      (v:=fun y : X × Obj B => Hist.cons y.2 (v y.1)) (by
        rintro (_|j)
        · exact BoundedDef.Term.snd Γ f
        exact (a j).fst _) (c.fst _)
    exact h.ex (BoundedDef.olds B.H)

#print axioms names_def
#print axioms Stored.bounded
#print axioms Code.bounded
end R5HighAux.Old
