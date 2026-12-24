import R5WReadRows

/-! Build the row table and equality bits locally from two head formulas. -/
set_option autoImplicit false
namespace R5WRead
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {d r : Num V → Old V} {P : Old V → Old V → Prop}

/-- A relation of the head, readable at slots 0 and 5. -/
structure Rule (V : ℕ → U → U → Prop) (P : Old V → Old V → Prop) where
  q : Formula
  m : Matrix false q
  fr : ∀ i, q.free false i → i = 0 ∨ i = 5 ∨ 7 ≤ i
  env : ℕ → Old V
  read : ∀ σ : ℕ → Old V, (∀ i, 7 ≤ i → σ i = env i) →
    (q.Real (part V) (fun _ => True) σ (fun _ _ => False) ↔ P (σ 0) (σ 5))

theorem Rule.map (T : Rule V P) (ad : Admissible H d)
    (spec : ∀ n y, P (d n) y ↔ r n = y) : Admissible H r := by
  obtain ⟨g,t⟩ := ad
  let q := Formula.ex 3 (.and (Graph.entry 6 0 3) (.ex 0 (.and (.eq 0 3) T.q)))
  have m : Matrix false q := .exists' _ rfl (.both (Pure.entry_matrix _ _ _)
    (.exists' _ rfl (.both (.eq _ _) T.m)))
  have fr (i) (a : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have := T.fr i
    have b := Pure.entry_slots 6 0 3 i
    simp only [q,free,forall_const] at a
    grind only
  let σ := update T.env 6 g
  let Q := fun x y => q.Real (part V) (fun _ => True)
    (update (update σ 0 x) 5 y) (fun _ _ => False)
  have eq (n y) : Q (OldInduction.old H n) y ↔ r n = y := by
    simp (disch := decide) only [Q,q,σ,Real,Graph.entry_real,update_self,update_of_ne,exists_eq_left,t.2,
      exists_eq_left']
    rw [T.read _ (by intro i l; simp (disch := omega) only [update_of_ne])]
    simpa using spec n y
  have fn (x) (mx : Mem (part V) x (NatPlus.wObj H)) : ∃ y, ∀ z, Q x z ↔ z = y := by
    obtain ⟨n,rfl⟩ := NatPlus.numbers H _ mx
    exact ⟨_,fun z => (eq n z).trans eq_comm⟩
  obtain ⟨v,dom,e⟩ := Image.graph H.model q m fr σ _ Q (fun _ _ => Iff.rfl) fn
  exact ⟨v,dom,fun n y => (e _ _).trans ((and_iff_right (NatPlus.mem H n)).trans (eq n y))⟩

theorem Rule.square (H : HeadData V) (T : Rule V P) (s : Old V) :
    ∃ g : Old V, ∀ x y, Mem (part V) x s → Mem (part V) y s →
      (Graph.Entry (part V) g x y ↔ P x y) := by
  obtain ⟨b,p⟩ := TestGraphs.product H.model s s
  let q := Formula.ex 2 (.ex 5 (.and (Graph.pair 0 2 5) (.ex 0 (.and (.eq 0 2) T.q))))
  have m : Matrix false q := .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
    (.exists' _ rfl (.both (.eq _ _) T.m))))
  have fr : ¬q.free false 2 := by simp [q,free]
  obtain ⟨g,t⟩ := H.model.separate q m fr (update T.env 1 b) (fun _ _ => False)
  have eq (z) : Mem (part V) z g ↔ Mem (part V) z b ∧
      ∃ x y, Graph.Pair (part V) z x y ∧ P x y := by
    rw [t]
    simp (disch := decide) only [q,Real,Graph.pair_real,update_self,update_of_ne,exists_eq_left]
    refine and_congr_right fun _ => exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
    refine (T.read _ ?_).trans ?_
    · intro i l; simp (disch := omega) only [update_of_ne]
    simp
  refine ⟨g,fun x y mx my => ⟨?_,?_⟩⟩
  · rintro ⟨z,mz,w⟩
    obtain ⟨_,r,u,e,h⟩ := (eq z).mp mz
    obtain ⟨rfl,rfl⟩ := w.injective e
    exact h
  intro h
  obtain ⟨z,w⟩ := Image.pair H.model x y
  exact ⟨z,(eq z).mpr ⟨(p z).mpr ⟨_,mx,_,my,w⟩,_,_,w,h⟩,w⟩

/-- Three unions suffice to cover all values across a given set of graphs. -/
theorem values (H : HeadData V) (s : Old V) : ∃ w : Old V, ∀ z x y,
    Mem (part V) z s → Graph.Entry (part V) z x y → Mem (part V) y w := by
  obtain ⟨a,ha⟩ := PairLex.unionSet H.model s
  obtain ⟨b,hb⟩ := PairLex.unionSet H.model a
  obtain ⟨w,hw⟩ := PairLex.unionSet H.model b
  refine ⟨w,?_⟩
  rintro z x y m ⟨p,l,q⟩
  obtain ⟨v,h,k⟩ := q.coords.mpr (.inr (rfl : y = y))
  exact (hw _).mpr ⟨_,(hb _).mpr ⟨_,(ha _).mpr ⟨_,m,l⟩,h⟩,k⟩

/-- No old set of all mothers or all keys. The graph and the square of
equality bits are constructed only on this one physical request. -/
theorem makeRows (ad : Admissible H d) (form : Rule V P)
    (spec : ∀ n y, P (d n) y ↔ r n = y)
    (len : Num V → Num V) (child : Num V → Num V → Old V) (key : Old V → B)
    (dom : ∀ n, Graph.OnDomain (part V) (r n) (OldInduction.old H (len n)))
    (cell : letI := numOrder H; ∀ n j, j < len n → At H (r n) j (child n j))
    {Q : Old V → Old V → Prop} (same : Rule V Q)
    (comp : letI := numOrder H; ∀ n m j, j < len n → j < len m →
      (Q (child n j) (child m j) ↔ key (child n j) = key (child m j))) :
    ∃ R : Rows H B, R.row = r ∧ R.len = len ∧ R.child = child ∧ R.key = key := by
  letI := numOrder H
  obtain ⟨g,t⟩ := form.map ad spec
  obtain ⟨s,b⟩ := Image.double H.model g g
  obtain ⟨v,l⟩ := values H s
  obtain ⟨w,u⟩ := values H v
  have mem (n j) (a : j < len n) : Mem (part V) (child n j) w :=
    u _ _ _ (l _ _ _ ((b g).mpr (.inl rfl)) ((t.2 n _).mpr rfl)) (cell n j a)
  obtain ⟨e,k⟩ := same.square H w
  exact ⟨⟨r,⟨g,t⟩,len,child,dom,cell,key,e,fun n m j a c =>
    (k _ _ (mem _ _ a) (mem _ _ c)).trans (comp _ _ _ a c)⟩,rfl,rfl,rfl,rfl⟩

#print axioms makeRows
end R5WRead
