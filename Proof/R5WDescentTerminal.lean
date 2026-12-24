import R5WDescentCuts

/-! Selecting a request *after* the terminal initial descent has been read.
One fixed issuance survives all events, including the last. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {i : ℕ} {ex : Bool} [LinearOrder E] {C : Events V E}
  {T : E → Fibre H K S} {A : Raw (Tests V)}

/-- Retention is a local rule on earlier flags and already chosen mothers.
An actual flag may also serve restricted requests not used here. -/
structure Register (C : Events V E) (c : Carrier T) (slots : Slots H) (β : E → Label H) where
  kept : O H → E → Prop
  small : ∀ a, Def V {C.code} (kept a)
  frozen : ∀ e r, c.chosen e r → (T e).name r = ⊥ ∨
    ∃ j t, slots.atSlot r j t ∧ (T e).name r = ↑t
  floor : ∀ e r, c.chosen e r → β e ≤ (T e).name r
  check : ∀ a g d, Issued H a g → zero H < a → Represents H g d →
    (∀ n j t, slots.atSlot (d n) j t → t < a) → ∀ e,
    (∀ u, u < e → kept a u) → β e < ↑a →
    (∀ n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a) → kept a e

variable {c : Carrier T} {slots : Slots H} {β : E → Label H}

/-- The quantified columns are all positions in a single old graph. -/
theorem retained (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    {T : E → Fibre M.toHeadData K S} {c : Carrier T} {slots : Slots M.toHeadData}
    {β : E → Label M.toHeadData} (m : Stamped C) (R : Register C c slots β)
    (last : E) (top : ∀ e, e ≤ last) {d : Num V → Old V}
    (ad : Admissible M.toHeadData d) (sel : ∀ n, c.chosen last (d n)) :
    ∃ a g, Issued M.toHeadData a g ∧ Represents M.toHeadData g d ∧ zero M.toHeadData < a ∧
      (∀ n j t, slots.atSlot (d n) j t → t < a) ∧ (∀ e, R.kept a e) ∧
      ∀ e n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a := by
  obtain ⟨g,rep⟩ := ad
  obtain ⟨a,ticket,positive,high⟩ := issueAbove M names slots rep (zero M.toHeadData)
  have active (e : E) (n) : c.chosen e (d n) ∧ (T e).name (d n) < ↑a := by
    have pick : c.chosen e (d n) := by
      rcases (top e).lt_or_eq with l|rfl
      · exact c.earlier _ _ (c.subset _ _ (sel n)) _ l
      exact sel n
    refine ⟨pick,?_⟩
    rcases R.frozen e _ pick with b|⟨j,t,u,v⟩
    · rw [b]; exact WithBot.bot_lt_coe _
    rw [v]; exact WithBot.coe_lt_coe.mpr (high _ _ _ u)
  refine ⟨a,g,ticket,rep,positive,high,?_,active⟩
  apply m.induction M.toHeadData (R.small a)
  intro e ih
  obtain ⟨q,l⟩ := active e (BareNumbers.numbers M.toHeadData).zero
  exact R.check _ _ _ ticket positive rep high e ih ((R.floor _ _ q).trans_lt l) (active e)

/-- The forest-specific inputs for a retained request are local at each cut.
`sender` only concerns strict drops at or above the first bad fibre. -/
structure Local [LinearOrder K] [LinearOrder S]
    [LinearOrder (Num V)] [OrderBot (Num V)]
    (C : Events V E) (c : Carrier T) (β : E → Label H)
    (D : Tails (Num V) (Old V)) (p : Ranking H) (a : O H) where
  pool : Pool C T (↑a : Label H)
  out : E → Num V → Old V
  read : Readable C out
  choose : ∀ e, (∃ v, (T e).candidate D (↑a) v) → Best (T e) D p.rank (↑a) (out e)
  chosen : ∀ e, Best (T e) D p.rank (↑a) (out e) → ∀ n, c.chosen e (out e n)
  change : ∀ u e, u < e → (∀ g, g < e → g ≤ u) → Shift (T u) (T e) ↑a
  sender : ∀ u e, u < e → (∀ g, g < e → g ≤ u) → ∀ r, c.chosen u r →
    (T u).name r = ↑a → β e ≤ (T e).name r → (T e).name r < ↑a →
    ∃ z, (T e).selected D z ∧ (T e).name z = (T e).name r ∧
      (T e).key r < (T e).key z ∧ (T e).size r < (T e).size z

variable [LinearOrder K] [LinearOrder S]

theorem terminal (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} {c : Carrier T} {slots : Slots M.toHeadData}
    {β : E → Label M.toHeadData} (m : Stamped C) (R : Register C c slots β)
    (cuts : Cursors M.toHeadData T) (p : Ranking M.toHeadData)
    (last : E) (top : ∀ e, e ≤ last)
    (spent : ∀ r, (T last).member r → (T last).name r = ⊥) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    (∀ e, (T e).leastBad D (β e)) →
    (∀ a, (∀ e, R.kept a e) → ∃ q : Local C c β D p a, ClosedAtLimits M.toHeadData q.out) →
    (∀ d : Num V → Old V, Admissible M.toHeadData d → StrictAnti ((T last).key ∘ d) →
      ∀ a g, Issued M.toHeadData a g → Represents M.toHeadData g d → zero M.toHeadData < a →
      (∀ n j t, slots.atSlot (d n) j t → t < a) → (∀ e, R.kept a e) →
      (∀ e n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a) →
      ∀ f, (∀ u, ¬u < f) → ∃ v, (T f).candidate D ↑a v) →
    ¬ ∃ d, Admissible M.toHeadData d ∧ (∀ n, c.chosen last (d n)) ∧
      StrictAnti ((T last).key ∘ d) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  rintro D adm firstBad data readback ⟨d,ad,sel,desc⟩
  obtain ⟨a,g,ticket,rep,pos,high,all,active⟩ := retained M names m R last top ad sel
  obtain ⟨q,closed⟩ := data a all
  let s : Schedule E (Num V) (Old V) (Label H) K S (Lex (O H × O H)) :=
    ⟨T,D,p.rank,priority p h D (by rw [adm]; exact fun _ x => x),↑a,q.out,q.choose⟩
  have good : s.Good last := by
    refine propagate M names p h m s rfl adm q.read closed (q.pool.bit H h D adm)
      (readback d ad desc a g ticket rep pos high all active) ?_ ?_ last
    · intro u e l prev best
      have mem : ∀ n, (T e).member (q.out u n) := by
        intro n
        apply c.full _ ⟨⟨u,l⟩⟩
        intro t le
        rcases (prev t le).eq_or_lt with rfl|lt
        · exact q.chosen _ best n
        exact c.earlier _ _ (best.valid.2.1 n).1 _ lt
      have moved := (q.change u e l prev).moved h adm best.valid mem
      exact moved.special (firstBad e) (fun n => q.sender _ _ l prev _
        (q.chosen _ best n) (best.valid.2.1 n).2)
    intro e ne many ih
    exact cuts.limit h c e ne many q.out (fun u l => q.chosen _ (ih u l))
  obtain ⟨mem,eq⟩ := good.1.valid.2.1 ⊥
  exact WithBot.coe_ne_bot (eq.symm.trans (spent _ mem))

#print axioms retained
#print axioms terminal
end R5WDescent
