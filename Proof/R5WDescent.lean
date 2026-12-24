import R5WDescentGrid
import R5WDescentLocal

/-! From a conditional selection procedure to exclusion of *any* initial bad pool.
An actual forest application must prove the local comparison and readback laws. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock R4Forest R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {i : ℕ} {ex : Bool}
  [LinearOrder E] [LinearOrder K] [LinearOrder S] {C : Events V E} {A : Raw (Tests V)}

/-- The only graph closure assumptions concern actual limit outputs. The
bottom bad pool may have any name. No terminal candidate is an input. -/
theorem noSeed (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (mix : NatPlus.Mixed M.toHeadData A)
    {T : E → Fibre M.toHeadData K S} {c : Carrier T} {slots : Slots M.toHeadData}
    {β : E → Label M.toHeadData} (m : Stamped C) (R : Register C c slots β)
    (cuts : Cursors M.toHeadData T) (p : Ranking M.toHeadData)
    (b : FirstNames M.toHeadData C β)
    (first last : E) (bottom : ∀ e, first ≤ e) (top : ∀ e, e ≤ last)
    (spent : ∀ r, (T last).member r → (T last).name r = ⊥)
    (move : ∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    (∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
      D.shift = (PA.numbers A).plus →
      (∃ d, Initial C c β D p d ∧ ClosedAtLimits M.toHeadData d) ∧
      (∀ a, (∀ e, R.kept a e) → ∃ q : Local C c β D p a, ClosedAtLimits M.toHeadData q.out) ∧
      (∀ d : Num V → Old V, Admissible M.toHeadData d → StrictAnti ((T last).key ∘ d) →
        ∀ a g, Issued M.toHeadData a g → Represents M.toHeadData g d → zero M.toHeadData < a →
        (∀ n j t, slots.atSlot (d n) j t → t < a) → (∀ e, R.kept a e) →
        (∀ e n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a) →
        ∃ v, (T first).candidate D ↑a v)) →
    ¬ ∃ a v, Admissible M.toHeadData v ∧
      (∀ n, (T first).member (v n) ∧ (T first).name (v n) = a) ∧ StrictAnti ((T first).key ∘ v) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  rintro fields ⟨a,v,ad,mem,desc⟩
  obtain ⟨D,adm,plus⟩ := old_tails names h mix
  obtain ⟨⟨d,q,closed⟩,localData,read⟩ := fields D adm plus
  have eq (f) (l : ∀ u, ¬u < f) : f = first :=
    le_antisymm (le_of_not_gt (l first)) (bottom f)
  have seed (f) (l : ∀ u, ¬u < f) : ∃ a v, (T f).candidate D a v := by
    rw [eq f l]
    exact ⟨a,v,by rw [adm]; exact ad,mem,desc⟩
  have init := initial M names closed h c cuts m b p D adm q seed move
  have stop := terminal M names h m R cuts p last top spent D adm (fun e => (init e).1) localData
    (fun x ok lt y g hit rep pos high kept earlier f l => by
      rw [eq f l]
      exact read x ok lt y g hit rep pos high kept earlier)
  obtain ⟨_,best,sel,_⟩ := init last
  apply stop
  exact ⟨d last,by rw [← adm]; exact best.valid.1,sel,best.valid.2.2⟩

/-- Raw program indices, before any `Declared.Order` has been constructed.
The negative test in the conclusion is precisely the eliminated program test. -/
theorem safe_raw (k : ℕ) (domCode : Option ℕ) (r : ℕ)
    (lin : ∀ {X : Type} (W : ℕ → X → X → Prop) (M : Thin.Model true k W),
      let R := Eliminate.relation M.toHeadData
      IsStrictTotalOrder {z // Descent.inside R domCode z} (fun z y => R r z.val y.val))
    (stop : ∀ {X : Type} (W : ℕ → X → X → Prop) (M : Thin.Model true k W),
      BareRun.Named M.toHeadData →
      letI := numOrder M.toHeadData
      ∀ f : Num W → Num W, BoundedDef.Calc M.toHeadData {BoundedDef.nat} f →
        (∀ n, Descent.inside (Tests W) domCode (f n)) →
        (∀ n m, n < m → Tests W r (f m) (f n)) → False) :
    ∀ {X : Type} (W : ℕ → X → X → Prop) (M : Thin.Model true k W),
      let R := Eliminate.relation M.toHeadData
      ¬ ∃ B, Reals W B ∧ Descent.Path R (Descent.restrict R domCode r) B := by
  intro X W M
  obtain ⟨N,names⟩ := Eliminate.expanded M
  have order := lin W M
  dsimp only at order ⊢
  rw [← Eliminate.tests_eq] at order ⊢
  rintro ⟨B,real,desc⟩
  obtain ⟨f,w,_,dom,lt⟩ := path_raw names domCode r real desc order
  exact stop _ N names f w dom lt

#print axioms noSeed
#print axioms safe_raw
end R5WDescent
