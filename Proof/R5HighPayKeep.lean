import R5HighPayIssue
import R5HighCutsSlice
import R5WDescentTerminal

/-! 先定末切母列，再从底表中找同一枚签发。只对已给出的 `Slice` 读值。
    `prior` 限于严格早切，第一表的先前条件为空。 -/
set_option autoImplicit false
namespace R5HighPay
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock R5WDescent R5HighCuts BoundedDef
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {T : E → Fibre H K S} {c : Carrier T} {s : Slots H}
  {p : E → Slice H} {C : Events V E}

structure Flags (c : Carrier T) (s : Slots H) (p : E → Slice H) : Prop where
  chosen : ∀ e x, c.chosen e x → (p e).selected x
  prior : ∀ e a, (∀ u, u < e → (p u).kept a) → (p e).prior a
  short : ∀ e (a : O H) x, (T e).name x < ↑a → (∀ j t, s.atSlot x j t → t < a) → (p e).short a x
  frozen : ∀ e x, c.chosen e x → (T e).name x = ⊥ ∨
    ∃ j t, s.atSlot x j t ∧ (T e).name x = ↑t

def InductFlags (p : E → Slice H) : Prop := ∀ a,
    (∀ e, (∀ u, u < e → (p u).kept a) → (p e).kept a) → ∀ e, (p e).kept a

theorem induction (stamp : Stamped C) (read : Slice.Readable {C.code} p) : InductFlags p := by
  intro a
  exact stamp.induction H (read.kept_def (π := id) (fun _ h => .inl h) (fun _ => a) (Term.const _))

theorem retained (vl : Constructible Truth.checks (part V)) (st : Stored s)
    (laws : Flags c s p) (ind : InductFlags p) {last : E} (top : ∀ e, e ≤ last)
    {d : Num V → Old V} (ad : Admissible H d) (sel : ∀ n, c.chosen last (d n)) (b : O H) :
    ∃ a g, Issued H a g ∧ Represents H g d ∧ zero H < a ∧ b < a ∧
      (∀ n j t, s.atSlot (d n) j t → t < a) ∧ (∀ e, (p e).kept a) ∧
      ∀ e n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a := by
  obtain ⟨g,rep⟩ := ad
  obtain ⟨a,ticket,pos,l,high⟩ := issue vl st rep b
  have active (e : E) (n) : c.chosen e (d n) ∧ (T e).name (d n) < ↑a := by
    have pick : c.chosen e (d n) := by
      rcases (top e).lt_or_eq with lt|rfl
      · exact c.earlier _ _ (c.subset _ _ (sel n)) _ lt
      exact sel n
    refine ⟨pick,?_⟩
    rcases laws.frozen e _ pick with h|⟨j,t,hit,eq⟩
    · rw [h]; exact WithBot.bot_lt_coe _
    rw [eq]; exact WithBot.coe_lt_coe.mpr (high _ _ _ hit)
  refine ⟨a,g,ticket,rep,pos,l,high,ind a ?_,active⟩
  intro e ih
  refine ((p e).request ticket rep).mpr ⟨pos,laws.prior e a ih,?_⟩
  intro n
  obtain ⟨pick,lt⟩ := active e n
  exact ⟨laws.chosen _ _ pick,laws.short _ _ _ lt (high n)⟩

#print axioms retained
end R5HighPay
