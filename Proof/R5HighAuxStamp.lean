import R5HighAuxOld

/-! 旧序数前缀和及其图的固定译式。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct HeadClock.OldDef Formula EdgeCode

variable {K n : ℕ} {B : Base}

abbrev Time (K : ℕ) (B : Base) := Lex (Keys K (Ord B))

def digits (B : Base) (v : Time K B) := ordObj B ∘ ofLex v

noncomputable def sums (B : Base) (v : Time K B) :=
  ordObj B ∘ (HeadClock.accum B.H).sums (ofLex v)

def stamped (B : Base) (x y : Keys K (Obj B)) :=
  ∃ t : Time K B, digits B t = x ∧ sums B t = y

abbrev Pair (K : ℕ) (B : Base) := Keys K (Obj B) × Keys K (Obj B)

def input (i : Fin (K+1) ⊕ Fin (K+1)) : Var (Pair K) := fun _ z =>
  Sum.elim z.1 z.2 i

theorem stamp_def (K : ℕ) :
    HeadClock.OldDef.Def (Set.range (input (K:=K))) (fun B x => stamped B x.1 x.2) := by
  unfold stamped
  change HeadClock.OldDef.Def (X:=Pair K) _ (fun B x => ∃ v : Keys K (Ord B),
    digits B (toLex v) = x.1 ∧ sums B (toLex v) = x.2)
  apply HeadClock.NameCode.existsVec
  intro Y Δ π m v a
  apply HeadClock.OldDef.Def.and
  · refine (HeadClock.OldDef.Def.finite (p:=fun i B y => ordObj B (v B y i) = (π B y).1 i)
      (fun i => HeadClock.OldDef.Def.eq (a i) (m (u:=input (.inl i)) ⟨_,rfl⟩))).congr ?_
    exact fun _ _ => funext_iff.symm
  refine (HeadClock.OldDef.Def.finite (p:=fun i B y => sums B (toLex (v B y)) i = (π B y).2 i)
    (fun i => (fold_graph (d:=v) (fun j => (a j).graph) (i.val+1)).eq
      (m (u:=input (.inr i)) ⟨_,rfl⟩).graph)).congr ?_
  exact fun _ _ => funext_iff.symm

theorem stamp (n : ℕ) (u w : Keys K ℕ) (d : ℕ) (hu : ∀ i, u i < d) (hw : ∀ i, w i < d) :
    ∃ f : Form K n, ∀ {Z O : Type} {B : Base} {M : Z → Z → Prop} {ρ : Z → O}
        {J : Fin n → Lex (Keys K O) → Z → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}
        {j : Obj B → Z} {x y : Keys K (Obj B)}, Copy K B j M ρ →
        (∀ i, σ (u i) = j (x i)) → (∀ i, σ (w i) = j (y i)) →
        (f.eval M ρ J σ τ ↔ stamped B x y) := by
  classical
  obtain ⟨p,m,e,h,t⟩ := stamp_def K
  have aux (i) : ∃ a, p.free false i → input a = e i := by
    by_cases l : p.free false i
    · obtain ⟨a,r⟩ := h i l
      exact ⟨a,fun _ => r⟩
    exact ⟨.inl 0,fun a => (l a).elim⟩
  choose a l using aux
  let b := Sum.elim u w ∘ a
  have small (i) : b i < d := by unfold b; rw [comp_apply]; cases a i <;> [apply hu; apply hw]
  obtain ⟨f,g⟩ := Script.pure_script m (guard K) b d small
  refine ⟨embed f,?_⟩
  intro Z O B M ρ J σ τ j x y c hx hy
  rw [embed_eval]
  refine (g (s:=fun i => input (a i) B (x,y)) c.inj c.mem c.scope ?_).trans ?_
  swap
  · refine Iff.trans ?_ (t B (x,y))
    apply (Ren.identity p).transfer _ (fun _ _ => rfl)
    intro i hi
    simp only [id_eq,l i hi]
  intro i
  simp only [b,comp_apply]
  cases a i with
  | inl k => exact hx k
  | inr k => exact hy k

#print axioms stamp_def
#print axioms stamp
end R5HighAux.Old
