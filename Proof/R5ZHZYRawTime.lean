import R5ZHZYRawPrice
/-! 参照 R5WClockRead 和 NameOffset，将左右戳、序数加法限制到旧参数。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock PairLex
open OneY.PairPTO.ACA Second Bare.Endpoint.Local R5WFreeze.Safe R5WClock
open HullTriangle (mark)
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
theorem strip_def (k b : O H) {x : X → O H} {w : X → Old V}
    (a : Term H Γ (fun t => mark (x t))) (d : Term H Γ (fun t => (w t).val)) :
    Def H Γ (fun t => Strip H k (x t) b (w t)) := by
  refine allOld H ?_
  intro Y Δ π m z c
  refine (mem_old_def c (m.term d)).iff ?_
  refine exOrd ?_
  intro T Θ ρ l u h
  refine exOrd ?_
  intro W Λ τ q v r
  have first := q.term h
  have z' := (l.trans q).term c
  have arg := (m.trans (l.trans q)).term a
  exact (pair_old_def (H := H) (x := obj H ∘ u ∘ τ) (y := obj H ∘ v) z' first r).and
    ((lt_mark (y := fun _ => k) r (Term.const H (.old (obj H k).property))).and
      ((lt_mark first arg).or ((eq_mark first arg).and (lt_mark (y := fun _ => b) r (Term.const H (.old (obj H b).property))))))

theorem side_def (b : Bool) {x z : X → O H} (a : Term H Γ (fun t => mark (x t)))
    (d : Term H Γ (fun t => mark (z t))) : Def H Γ (fun t => side (x t) b = z t) := by
  let k := next H (next H (zero H))
  have p : Def H Γ (fun t => ∃ w, Strip H k (x t) (bit H b) w ∧
      PairLex.Size (part V) w (obj H (z t))) := by
    refine exOld H ?_
    intro Y Δ π m w c
    exact (strip_def k (bit H b) (m.term a) c).and
      (size_def (H := H) (b := obj H ∘ z ∘ π) c (m.term d))
  apply p.congr
  intro t
  obtain ⟨w,g,h⟩ := (stripSize H k (x t) (bit H b) (bit_bound H b)).choose_spec
  constructor
  · rintro ⟨v,r,s⟩
    obtain rfl := Image.ext H.model fun i => (g i).trans (r i).symm
    exact obj_inj H (size_unique H.model (g.pairs H) h s)
  intro e
  rw [← e]
  exact ⟨w,g,h⟩

theorem add_def {x y z : X → O H}
    (p : Term H Γ (fun u => digit H (x u))) (q : Term H Γ (fun u => digit H (y u)))
    (r : Term H Γ (fun u => digit H (z u))) :
    Def H Γ (fun u => add H (x u) (y u) = z u) := by
  let e (i : ℕ) (u : X) := obj H (if i = 2 then x u else if i = 3 then y u else
      if i = 4 then z u else if i = 10 then zero H else next H (zero H))
  have t (i) : Term H Γ (fun u => (e i u).val) := by
    by_cases b : i = 2
    · subst i; exact p
    by_cases a : i = 3
    · subst i; exact q
    by_cases l : i = 4
    · subst i; exact r
    simp only [e,if_neg a,if_neg b,if_neg l]
    exact Term.const H (.old (obj H (if i = 10 then zero H else next H (zero H))).property)
  refine (Def.head H sum_matrix e t).congr fun u => sum_real.trans ?_
  constructor
  · rintro ⟨s,h,m⟩
    have f := spec H (x u) (y u)
    have eq : s = sumSet H (x u) (y u) := Image.ext H.model fun i =>
      (h i).trans (f.spec i).symm
    subst s
    exact obj_inj H (size_unique H.model f.pairs (add_spec H _ _) m)
  rintro f
  exact ⟨_,(spec H (x u) (y u)).spec,show Size _ _ (obj H (z u)) from f ▸ add_spec H (x u) (y u)⟩

end
end R5ZHZYRaw
