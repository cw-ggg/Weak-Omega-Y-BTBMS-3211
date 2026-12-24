import R5WClockRun
import OneYTruth.Gap.BudgetRead

/-! Reading indices from old group codes by bounded formulas. -/
set_option autoImplicit false
namespace R5WClock
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OmegaY.PTO.Gap.Thin.Canonical HeadClock BoundedDef HullTriangle
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {Z : Num V} {Γ : Set (X → U)}

theorem strip_def (k b : O H) {x : X → O H} {w : X → Old V}
    (a : Term Γ (fun t => mark (x t))) (d : Term Γ (fun t => (w t).val)) :
    Def V Γ (fun t => Strip H k (x t) b (w t)) := by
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
    ((lt_mark (y := fun _ => k) r (Term.const _)).and
      ((lt_mark first arg).or ((eq_mark first arg).and (lt_mark (y := fun _ => b) r (Term.const _)))))

theorem side_def (b : Bool) {x z : X → O H} (a : Term Γ (fun t => mark (x t)))
    (d : Term Γ (fun t => mark (z t))) : Def V Γ (fun t => side (x t) b = z t) := by
  let k := next H (next H (zero H))
  have p : Def V Γ (fun t => ∃ w, Strip H k (x t) (bit H b) w ∧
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

/-- Axis points may take the height marker, old ordinal prices cannot. -/
theorem old_point {x : X → O H} (p : Eval V Γ mark x) : Point H Γ (fun t => (x t).val) := by
  have w : Def V (up Γ Axis.val) (fun z : X × Axis H => ∃ y : O H,
      x z.1 = y ∧ y.val = z.2) := by
    refine exOrd ?_
    intro Y Δ π m y a
    have g : Def V Δ (fun u => x (π u).1 = y u) := by
      apply Def.comp p (fun u => ((π u).1,y u))
      rintro _ (rfl|⟨⟨f,h⟩,rfl⟩)
      · exact a
      exact m.term ((show Term Γ f from .inl h).fst Axis.val)
    exact g.and ((Def.eq a (m.term (Term.snd Γ Axis.val))).congr fun _ => Axis.injective.eq_iff)
  exact w.congr fun _ => by simp

theorem side_eval (b : Bool) {x : X → O H} (p : Eval V Γ mark x) :
    Eval V Γ mark (fun t => side (x t) b) := by
  have w : Def V (up Γ mark) (fun z : X × O H => ∃ y : O H,
      x z.1 = y ∧ side y b = z.2) := by
    refine exOrd ?_
    intro Y Δ π m y a
    apply Def.and
    · apply Def.comp p (fun u => ((π u).1,y u))
      rintro _ (rfl|⟨⟨f,h⟩,rfl⟩)
      · exact a
      exact m.term ((show Term Γ f from .inl h).fst mark)
    exact side_def b a (m.term (Term.snd Γ mark))
  exact w.congr fun _ => by simp

theorem issue_point {u : X → O H} (p : Term Γ (fun t => mark (u t))) :
    Point H Γ (fun t => slotDigit H (issue (u t))) :=
  old_point (x := fun t => next H (u t)) (HullTriangle.next_def (x := u ∘ Prod.fst)
    (p.fst mark) (Term.snd Γ mark))

variable {B : Fin (n+1) → Type} [∀ i, LinearOrder (B i)]
  (L : ∀ i, LocalOrder H (B i)) (closed : R4ReverseRecursion.NoNewSubsets V)
  (D : PacketTower.Data H (n+2) Z)

/-- Once the normalized group codes can be read, no extra graph for their
prices, side arithmetic, tuple packing, or translation to physical indices is needed. -/
theorem priced_tick_def (b : Bool) {v : X → Lex (∀ i, B i)} {s : X → Slot H}
    (codes : ∀ i, Eval V Γ old (fun t => (L i).code (v t i)))
    (slot : Point H Γ (fun t => slotDigit H (s t)))
    {j : X → U} (d : Term Γ j) :
    Def V Γ (fun t => tickAt D (toLex (toLex (price L closed (v t),b),s t)) = j t) := by
  apply tick_def D _ d
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [digits,Pi.toLex_apply,ofLex_toLex,Fin.snoc_last] using slot
  | cast i =>
    have p : Eval V Γ mark (fun t => (L i).rank closed (v t i)) :=
      (L i).rank_eval closed (codes i)
    by_cases h : i = Fin.last n
    · simpa only [digits,Pi.toLex_apply,ofLex_toLex,Fin.snoc_castSucc,cutDigits,if_pos h,price]
        using old_point (side_eval b p)
    simpa only [digits,Pi.toLex_apply,ofLex_toLex,Fin.snoc_castSucc,cutDigits,if_neg h,price]
      using old_point p

end
end R5WClock
