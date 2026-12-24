import R5WChoosePool

/-! Backward certificates as in Gap.HullIteration. The initial and
transition predicates may be partial. No trajectory is supplied. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}

structure Rule (V : ℕ → U → U → Prop) where
  root : Old V → Prop
  step : Old V → Old V → Prop

namespace Rule
variable (R : Rule V)

def Trail (H : HeadData V) (A : Raw (Tests V)) (t : Old V) :=
  ∀ i y, At H t i y → (i = A.zero → R.root y) ∧
    (∀ j, A.S j = i → ∃ x, At H t j x ∧ R.step x y)

def Reach (H : HeadData V) (A : Raw (Tests V)) (i : Num V) (y : Old V) :=
  ∃ t, R.Trail H A t ∧ At H t i y

structure Low (Γ : Set (X → U)) (r : X → Rule V) : Prop where
  root : Def V (up Γ old) (fun z => (r z.1).root z.2)
  step : Def V (up (up Γ old) old) (fun z => (r z.1.1).step z.1.2 z.2)

theorem low {r : X → Rule V} (w : Low Γ r) (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A) {i : X → Num V} {y : X → Old V}
    (n : Term Γ (nat ∘ i)) (v : Term Γ (old ∘ y)) :
    Def V Γ (fun z => (r z).Reach H A (i z) (y z)) := by
  obtain ⟨s,q⟩ := RowMatrix.succ_graph names.frame h
  refine exOld H ?_
  intro Y Δ π m t b
  refine Def.and ?_ (at_def H (g := t) (j := i ∘ π) (r := y ∘ π) b (m.term n) (m.term v))
  refine allNum H ?_
  intro Z Θ ρ k j u
  refine allOld H ?_
  intro W Λ σ l a d
  let f := k.trans l
  let g := m.trans f
  refine (at_def H (g := t ∘ ρ ∘ σ) (j := j ∘ σ) (r := a) (f.term b) (l.term u) d).imp ?_
  have zero : Def V Λ (fun z => j (σ z) = A.zero) :=
    (Def.eq (l.term u) (Term.const A.zero.val)).congr fun _ => Subtype.val_inj
  refine (zero.imp ?_).and ?_
  · apply w.root.comp (fun z => (π (ρ (σ z)),a z))
    rintro _ (rfl|⟨j,rfl⟩)
    · exact d
    exact g.term (.inl j.property)
  refine allNum H ?_
  intro B Ξ τ c o p
  have succ : Def V Ξ (fun z => A.S (o z) = j (σ (τ z))) :=
    (Def.entry (Term.const s.val) p (c.term (l.term u))).congr fun _ => (q _ _).trans eq_comm
  refine succ.imp (exOld H ?_)
  intro D Φ υ e x ix
  let ce := c.trans e
  refine (at_def H (g := t ∘ ρ ∘ σ ∘ τ ∘ υ) (j := o ∘ υ) (r := x)
    (ce.term (f.term b)) (e.term p) ix).and ?_
  apply w.step.comp (fun z => ((π (ρ (σ (τ (υ z)))),x z),a (τ (υ z))))
  rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
  · exact ce.term d
  · exact ix
  exact (g.trans ce).term (.inl j.property)

theorem base (h : letI := numOrder H; KeyDecode.Numbers A) {x : Old V}
    (b : R.root x) : R.Reach H A A.zero x := by
  letI := numOrder H
  obtain ⟨t,p⟩ := NatPlus.singleton H.model (OldInduction.old H A.zero) x
  have eq (i y) : At H t i y ↔ i = A.zero ∧ y = x :=
    (p _ _).trans (and_congr (OldInduction.old_inj H).eq_iff Iff.rfl)
  refine ⟨t,fun i y a => ?_,(eq _ _).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨rfl,rfl⟩ := (eq _ _).mp a
  exact ⟨fun _ => b,fun j e => (h.ne_zero j e).elim⟩

theorem tick (h : letI := numOrder H; KeyDecode.Numbers A) {i : Num V} {x y : Old V}
    (a : R.Reach H A i x) (b : R.step x y) : R.Reach H A (A.S i) y := by
  letI := numOrder H
  obtain ⟨g,q,r⟩ := a
  obtain ⟨t,p⟩ := NatPlus.extend H.model g (OldInduction.old H (A.S i)) y
  have eq (j z) : At H t j z ↔ At H g j z ∨ j = A.S i ∧ z = y :=
    (p _ _).trans (or_congr Iff.rfl (and_congr (OldInduction.old_inj H).eq_iff Iff.rfl))
  refine ⟨t,fun j z v => ?_,(eq _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (eq _ _).mp v with u|⟨rfl,rfl⟩
  · refine ⟨(q j z u).1,fun k e => ?_⟩
    obtain ⟨w,l,m⟩ := (q j z u).2 k e
    exact ⟨w,(eq _ _).mpr (.inl l),m⟩
  refine ⟨fun e => (h.ne_zero i e).elim,fun k e => ?_⟩
  obtain rfl := h.inj e
  exact ⟨x,(eq _ _).mpr (.inl r),b⟩

theorem run (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (small : ∀ {Y : Type} {Δ : Set (Y → U)} {j : Y → Num V} {z : Y → Old V},
      Term Δ (nat ∘ j) → Term Δ (old ∘ z) → Def V Δ (fun x => R.Reach H A (j x) (z x)))
    (start : ∃! y, R.root y)
    (move : ∀ i x, R.Reach H A i x → ∃! y, R.step x y) :
    ∃ d : Num V → Old V, Eval V {nat} old d ∧ (∀ i y, R.Reach H A i y ↔ d i = y) ∧
      R.root (d A.zero) ∧ ∀ i, R.step (d i) (d (A.S i)) := by
  letI := numOrder H
  have n : Term {nat} (nat (V := V)) := .inl rfl
  have test : Def V {nat} (fun i => ∃! y, R.Reach H A i y) := by
    unfold ExistsUnique
    refine exOld H ?_
    intro Y Δ π m y v
    refine (small (j := π) (z := y) (m.term n) v).and (allOld H ?_)
    intro Z Θ ρ l z w
    exact (small (j := π ∘ ρ) (z := z) ((m.trans l).term n) w).imp
      (eq_old_def (x := z) (y := y ∘ ρ) w (l.term v))
  have total : ∀ i, ∃! y, R.Reach H A i y := by
    apply names.frame.induction _ (test.reals H)
    intro i ih
    rcases h.pred i with rfl|⟨j,rfl⟩
    · obtain ⟨x,b,u⟩ := start
      refine ⟨x,R.base h b,?_⟩
      rintro y ⟨_,t,a⟩
      exact u y ((t _ _ a).1 rfl)
    obtain ⟨x,a,u⟩ := ih j ((h.agree _ _).mpr (h.step j))
    obtain ⟨y,b,w⟩ := move _ _ a
    refine ⟨y,R.tick h a b,?_⟩
    rintro z ⟨t,q,r⟩
    obtain ⟨m,s,v⟩ := (q _ _ r).2 j rfl
    obtain rfl := u m ⟨t,q,s⟩
    exact w _ v
  choose d read using fun i => (total i).exists
  have eq (i y) : R.Reach H A i y ↔ d i = y :=
    ⟨(total i).unique (read i),fun e => e ▸ read i⟩
  refine ⟨d,(small (j := Prod.fst) (z := Prod.snd) (n.fst old) (Term.snd _ _)).congr
    (fun _ => eq _ _),eq,?_,?_⟩
  · obtain ⟨x,b,_⟩ := start
    rw [(eq _ _).mp (R.base h b)]; exact b
  intro i
  obtain ⟨y,b,_⟩ := move i _ (read i)
  rw [(eq _ _).mp (R.tick h (read i) b)]
  exact b
end Rule
#print axioms Rule.low
#print axioms Rule.run
end R5WChoose
