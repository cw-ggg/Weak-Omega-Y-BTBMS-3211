import R5ZHZYTraceRules

/-! 限制所有常量，确保验算式可以放进原生的后继层。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second Bare.Endpoint.Local
open BoundedDef (up)
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r n : ℕ}
  {Γ : Set (X → U)}

abbrev ArgsAt (H : HeadData V) (Γ : Set (X → U)) (s : X → Vec V n) :=
  ∀ i, Term H Γ (fun x => (s x i).val)

abbrev Reads (H : HeadData V) (Γ : Set (X → U)) (T : X → Tables V 1 r) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
    ∀ i {s : Y → Vec V 1} {x : Y → Old V}, ArgsAt H Δ s → Term H Δ (old ∘ x) →
      Def H Δ (fun y => T (π y) i (s y) (x y))

theorem formula {T : X → Tables V 1 r} (f : Form 1 r n) {s : X → Vec V n}
    (h : Reads H Γ T) (p : ArgsAt H Γ s) : Def H Γ (fun z => f.holds (All V) (T z) (s z)) := by
  induction f generalizing X with
  | eq i j => exact (Def.eq (p i) (p j)).congr fun _ => Subtype.val_inj
  | mem i j => exact Def.mem (p i) (p j)
  | row i u x => exact h _ (Map.refl H Γ) i (s := fun z => s z ∘ u) (fun j => p (u j)) (p x)
  | neg _ ih => exact (ih h p).neg
  | and _ _ ih jh => exact (ih h p).and (jh h p)
  | ex f ih =>
    change Def H Γ (fun z => ∃ x, True ∧ f.holds (All V) (T z) (Fin.cons x (s z)))
    simp only [true_and]
    refine Def.ex (S := fun z : X × Old V => f.holds (All V) (T z.1) (Fin.cons z.2 (s z.1)))
      (ih (T := T ∘ Prod.fst) (s := fun z => Fin.cons z.2 (s z.1)) ?_ ?_) (olds H)
    · intro Y Δ π m
      exact h _ ((Map.fst H Γ old).trans m)
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact Term.snd H _ _
    | succ i => simp only [Fin.cons_succ]; exact (p i).fst _

abbrev KnowsTab (H : HeadData V) (Γ : Set (X → U)) (T : X → Tab H r) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
    ∀ i {q : Y → O H} {x : Y → Old V}, Term H Δ (mark ∘ q) → Term H Δ (old ∘ x) →
      Def H Δ (fun y => T (π y) i (q y) (x y))

theorem safe_ord (H : HeadData V) : Bound H H.height (mark (H:=H)) := ⟨.height,HullTriangle.bounded H⟩

theorem clause_small (f : Rules r) (z : Old V) {T : X → Tab H r} (i : Fin r)
    {q : X → O H} {x : X → Old V} (t : KnowsTab H Γ T)
    (a : Term H Γ (mark ∘ q)) (b : Term H Γ (old ∘ x)) :
    Def H Γ (fun y => clause f z (T y) i (q y) (x y)) := by
  unfold clause
  refine formula (T := fun y => mask (spread (T y)) i (vec (q y))) (f i) ?_ ?_
  · intro Y Δ π m j s v l d
    have p := ((Def.constProp H (idx i j = i)).imp
      (Def.mem (l 0) (m.term a))).congr (Q := fun y => idx i j = i → Prev (s y) (vec (q (π y))))
      (fun y => imp_congr_right fun _ => (prev_one (s y) (vec (q (π y)))).symm)
    refine p.and ?_
    unfold spread
    refine Def.ex (S := fun y : Y × O H => obj H y.2 = s y.1 0 ∧ T (π y.1) (idx i j) y.2 (v y.1))
      ?_ (safe_ord H)
    refine Def.and ?_
      (t _ (m.trans (Map.fst H Δ mark)) (idx i j) (Term.snd H _ _) (d.fst _))
    exact (Def.eq (Term.snd H Δ mark) ((l 0).fst _)).congr fun y => (Subtype.val_inj (a := obj H y.2) (b := s y.1 0))
  intro j
  simp only [input]
  split
  · exact a
  split
  · exact b
  exact Term.const H (.old z.property)

theorem time_le {i j : Fin r} {q y : X → O H} (a : Term H Γ (mark ∘ q))
    (b : Term H Γ (mark ∘ y)) : Def H Γ (fun z => atTime i (q z) ≤ atTime j (y z)) := by
  exact ((Def.constProp H (j < i)).or ((Def.constProp H (j = i)).and
    (Def.mem b a))).neg.congr fun _ => by rw [← not_lt,Prod.Lex.lt_iff]; rfl

namespace Job
variable (J : Job H r) {u g w : X → U} {q : X → O H} {x : X → Old V}

theorem code_small (i : Fin r) (v : Term H Γ w) (a : Term H Γ (mark ∘ q))
    (b : Term H Γ (old ∘ x)) : Def H Γ (fun y => J.Code (w y) i (q y) (x y)) := by
  exact ((pair (v.fst old) (Term.const H (.old (J.names.tag i).property)) (Term.snd H Γ old)).and
    (pair (Term.snd H Γ old) (a.fst old) (b.fst old))).ex (olds H)

theorem read_small (t : Term H Γ g) : KnowsTab H Γ (fun y => J.read (g y)) := by
  intro Y Δ π m i q x a b
  exact exists_mem (m.term t) (J.code_small i (Term.snd H _ _) (a.fst id) (b.fst id))

theorem pass_small (i : Fin r) (t : Term H Γ g) (a : Term H Γ (mark ∘ q)) :
    Def H Γ (fun y => J.Pass (g y) i (q y)) := by
  unfold Pass
  refine Def.finite H ?_
  intro j
  let m := Map.fst H Γ (mark (H:=H))
  let n := Map.fst H (up Γ (mark (H:=H))) (old (V:=V))
  let y := Term.snd H Γ (mark (H:=H))
  let x := Term.snd H (up Γ (mark (H:=H))) (old (V:=V))
  exact ((time_le (i:=j) (j:=i) y (m.term a)).imp
    (((J.read_small t _ (m.trans n) j (n.term y) x).iff
      (clause_small (T:=fun w => J.read (g w.1.1)) J.f J.z j (J.read_small ((m.trans n).term t)) (n.term y) x)).all
      (olds H))).all (safe_ord H)

theorem has_small (i : Fin r) (t : Term H Γ u) (a : Term H Γ (mark ∘ q)) :
    Def H Γ (fun y => J.Has (u y) i (q y)) :=
  exists_mem t (J.pass_small i (Term.snd H _ _) (a.fst id))

theorem pool_small (t : Term H Γ u) : KnowsTab H Γ (fun y => J.pool (u y)) := by
  intro Y Δ π m i q x a b
  let v := Term.snd H Δ (id : U → U)
  exact exists_mem (m.term t) ((J.pass_small i v (a.fst id)).and
    (J.read_small v _ (Map.refl H _) i (a.fst id) (b.fst id)))

theorem write_small (i : Fin r) (a : Term H Γ (mark ∘ q)) (t : Term H Γ u) (v : Term H Γ w) :
    Def H Γ (fun y => J.Write i (q y) (u y) (w y)) := by
  unfold Write
  refine Def.any H ?_
  intro j
  let m := Map.fst H Γ (mark (H:=H))
  let n := Map.fst H (up Γ (mark (H:=H))) (old (V:=V))
  let y := Term.snd H Γ (mark (H:=H))
  let x := Term.snd H (up Γ (mark (H:=H))) (old (V:=V))
  exact ((time_le (i:=j) (j:=i) y (m.term a)).and
    (((J.code_small j ((m.trans n).term v) (n.term y) x).and
      (clause_small (T:=fun w => J.pool (u w.1.1)) J.f J.z j (J.pool_small ((m.trans n).term t)) (n.term y) x)).ex
      (olds H))).ex (safe_ord H)

end Job
end R5ZHZYTrace
