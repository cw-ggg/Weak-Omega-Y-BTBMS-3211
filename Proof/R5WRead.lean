import R5WReadBody

/-! Integration with the terminal transfer, retaining the original table
and the original request graph. -/
set_option autoImplicit false
namespace R5WRead
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  [LinearOrder E] [LinearOrder K] [LinearOrder S] [LinearOrder L] [LinearOrder J]
  {i : ℕ} {ex : Bool} {C : Events V E} {T : E → Fibre H K S}
  {c : Carrier T} {slots : Slots H} {β : E → Label H}

def Eligible (c : Carrier T) (slots : Slots H) (first last : E) (a : O H) (r : Old V) : Prop :=
  c.chosen first r ∧ (T first).name r < ↑a ∧ c.chosen last r ∧ (T last).name r = ⊥ ∧
    ∀ j b, slots.atSlot r j b → b < a

/-- Each issue needs its bottom rule once, before any choice of a descending
sequence. Only retention in the bottom table is needed to read it. -/
def Bodies [LinearOrder (Num V)] [OrderBot (Num V)]
    (R : Register C c slots β) (D : Tails (Num V) (Old V))
    (closed : Table (Old V) Unit L J) (first last : E) : Prop :=
  ∀ a, zero H < a → R.kept a first → Nonempty
    (Body D (T first) (T last) closed slots a (Eligible c slots first last a))

theorem fields (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (R : Register C c slots β) (first last : E) (closed : Table (Old V) Unit L J)
    (spent : ∀ r, (T last).member r → (T last).name r = ⊥) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H → Bodies R D closed first last →
    ∀ d : Num V → Old V, Admissible H d → StrictAnti ((T last).key ∘ d) →
    ∀ a g, Issued H a g → Represents H g d → zero H < a →
    (∀ n j t, slots.atSlot (d n) j t → t < a) → (∀ e, R.kept a e) →
    (∀ e n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a) →
    ∃ v, (T first).candidate D ↑a v := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm bodies d _ desc a g issued rep pos high kept sel
  obtain ⟨P⟩ := bodies a pos (kept first)
  have valid (n) : Eligible c slots first last a (d n) :=
    ⟨(sel first n).1,(sel first n).2,(sel last n).1,
      spent _ (c.subset _ _ (sel last n).1),high n⟩
  obtain ⟨v,run,_⟩ := readback names h issued rep valid high D adm P desc
  exact ⟨v,run⟩

/-- Same output as the original transfer. Its last sequence-level input
is replaced by the displayed one-mother and two-record laws. -/
theorem noSeed (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (mix : NatPlus.Mixed M.toHeadData A)
    {T : E → Fibre M.toHeadData K S} {c : Carrier T} {slots : Slots M.toHeadData}
    {β : E → Label M.toHeadData} (m : Stamped C) (R : Register C c slots β)
    (cuts : Cursors M.toHeadData T) (p : Ranking M.toHeadData)
    (b : FirstNames M.toHeadData C β)
    (first last : E) (bottom : ∀ e, first ≤ e) (top : ∀ e, e ≤ last)
    (spent : ∀ r, (T last).member r → (T last).name r = ⊥)
    (move : ∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u))
    (closed : Table (Old V) Unit L J) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    (∀ D : Tails (Num V) (Old V), D.admissible = Admissible M.toHeadData →
      D.shift = (PA.numbers A).plus →
      (∃ d, Initial C c β D p d ∧ ClosedAtLimits M.toHeadData d) ∧
      (∀ a, (∀ e, R.kept a e) → ∃ q : Local C c β D p a, ClosedAtLimits M.toHeadData q.out) ∧
      Bodies R D closed first last) →
    ¬ ∃ a v, Admissible M.toHeadData v ∧
      (∀ n, (T first).member (v n) ∧ (T first).name (v n) = a) ∧ StrictAnti ((T first).key ∘ v) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro data
  apply R5WDescent.noSeed M names h mix m R cuts p b first last bottom top spent move
  intro D adm shift
  obtain ⟨init,loc,bodies⟩ := data D adm shift
  exact ⟨init,loc,fields names h R first last closed spent D adm bodies⟩

#print axioms fields
#print axioms noSeed
end R5WRead
