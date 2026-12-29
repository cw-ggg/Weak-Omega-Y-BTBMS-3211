import R5WDescentCuts
import OneYTruth.Gap.AuxSyntax

/-! 末切预选交的每个物理头都有一个较早的右切。头位从零起。
    正高价格针对截至该头的整个归约前缀，顶字重数是有限表号。 -/
set_option autoImplicit false
namespace R5HighPay
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {T : E → Fibre H K S}

abbrev Price (H : HeadData V) (m k : ℕ) := Lex (Fin (m+1) × Lex (Aux.Keys k (O H)))
abbrev Quote (H : HeadData V) (m k : ℕ) := Lex (Num V ⊕ Price H m k)

/-- `right e q` 只须覆盖实际发生的报价。`stop` 是右切首个未读位置的测试。
    `cost` 在纯空情形取从零起的末位置，故物理长度一恰在第一表。
    正高坐标的取值和保序只在 R₁ 选中的记录上使用。 -/
structure Rows (c : Carrier T) (f : Cursors H T) (first mid last : E)
    (len : Old V → Num V) (m k : ℕ) where
  before : first < mid
  after : mid < last
  top : ∀ e, e ≤ last
  cost : Old V → Num V → Quote H m k
  right : E → Quote H m k → Prop
  one : right first (toLex (.inl (BareNumbers.numbers H).zero))
  blank : ∀ i, i ≠ (BareNumbers.numbers H).zero → ∃ e, e < mid ∧ right e (toLex (.inl i))
  physical : letI := numOrder H
    ∀ x, c.chosen mid x → ∀ i, i < len x → ∀ j, cost x i = toLex (.inl j) → j = i
  high : letI := numOrder H
    ∀ x, c.chosen mid x → ∀ i, i < len x → ∀ p, cost x i = toLex (.inr p) →
      ∃ e, mid < e ∧ e < last ∧ right e (toLex (.inr p))
  increasing : letI := numOrder H
    ∀ x, c.chosen mid x → StrictMonoOn (cost x) (Set.Iio (len x))
  stop : letI := numOrder H
    ∀ e q, right e q → ∀ x, c.chosen mid x → (T e).member x → f.cut e x < len x →
      q < cost x (f.cut e x)
  bound : letI := numOrder H
    ∀ x, (T last).member x → f.cut last x ≤ len x
  empty : ∀ x, (T last).member x → f.cut last x = len x → (T last).name x = ⊥

variable {c : Carrier T} {f : Cursors H T} {first mid last : E} {len : Old V → Num V}
  {m k : ℕ} (w : Rows c f first mid last len m k) {x : Old V}

namespace Rows

theorem registered (sel : c.chosen mid x) : letI := numOrder H
    ∀ i, i < len x → ∃ e, e < last ∧ w.right e (w.cost x i) := by
  letI := numOrder H
  intro i hi
  generalize eq : w.cost x i = q
  obtain ⟨q,rfl⟩ := toLex.surjective q
  cases q with
  | inl j =>
    obtain rfl := w.physical _ sel _ hi _ eq
    by_cases h : j = (BareNumbers.numbers H).zero
    · exact ⟨_,w.before.trans w.after,by rw [h]; exact w.one⟩
    obtain ⟨e,l,r⟩ := w.blank _ h
    exact ⟨e,l.trans w.after,r⟩
  | inr p =>
    obtain ⟨e,_,l,r⟩ := w.high _ sel _ hi p eq
    exact ⟨e,l,r⟩

include w in
theorem paid (live : (T last).member x) : letI := numOrder H
    ∀ i, i < len x → ∃ e, e < last ∧ i < f.cut e x := by
  letI := numOrder H
  intro i hi
  have sel := c.earlier _ _ live _ w.after
  obtain ⟨e,l,r⟩ := w.registered sel i hi
  refine ⟨e,l,lt_of_not_ge fun le => ?_⟩
  have small := le.trans_lt hi
  have mem := c.subset _ _ (c.earlier _ _ live _ l)
  exact (not_lt_of_ge ((w.increasing _ sel).monotoneOn small hi le)) (w.stop e _ r _ sel mem small)

include w in
theorem finish (live : (T last).member x) : f.cut last x = len x := by
  letI := numOrder H
  refine le_antisymm (w.bound _ live) (le_of_not_gt fun l => ?_)
  obtain ⟨e,b,t⟩ := w.paid live _ l
  exact (f.mono _ _ _ b.le live).not_gt t

include w in
theorem spent (live : (T last).member x) : (T last).name x = ⊥ :=
  w.empty _ live (w.finish live)

include w in
theorem noPositive [LinearOrder K] [LinearOrder (Num V)] [OrderBot (Num V)]
    (D : R4Forest.Tails (Num V) (Old V)) (a : O H) (d : Num V → Old V) :
    ¬ (T last).candidate D (↑a) d := by
  intro h
  obtain ⟨mem,eq⟩ := h.2.1 ⊥
  exact WithBot.coe_ne_bot (eq.symm.trans (w.spent mem))

#print axioms finish
#print axioms noPositive
end Rows
end R5HighPay
