import R5WClockGrid
import R5WClockRank
import R4ReverseColors

/-! From homogeneous groups to left/right cuts, then to the model grid. -/
set_option autoImplicit false
namespace R5WClock
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OmegaY.PTO.Gap.Thin.Canonical HeadClock
open WordPrice R4ReverseColors
noncomputable section
variable {U C : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {B : Fin (n+1) → Type} [∀ i, LinearOrder (B i)]
  (L : ∀ i, LocalOrder H (B i)) (closed : R4ReverseRecursion.NoNewSubsets V)

/-- The types of the groups may differ, and may be internally finite words. -/
def price (v : Lex (∀ i, B i)) : Key H n :=
  toLex fun i => (L i).rank closed (v i)

theorem price_strict : StrictMono (price L closed) := by
  intro x y h
  obtain ⟨i,e,l⟩ := h
  exact ⟨i,fun j hj => congrArg ((L j).rank closed) (e j hj),(L i).rank_strict closed l⟩

/-- The empty-word clock uses the actual internal natural numbers, not an
external enumeration. The same key at zero also suffices for singleton rows. -/
def bare (H : HeadData V) (n : ℕ) (x : Num V) : Key H n :=
  toLex fun _ => HeadClock.cast H x

theorem bare_strict (H : HeadData V) (n : ℕ) :
    letI := numOrder H
    StrictMono (bare H n) := by
  letI := numOrder H
  exact fun _ _ h => ⟨0,fun _ l => (Fin.not_lt_zero _ l).elim,h⟩

def pos (row : Fin 5) (key : Key H n) (right : Bool) (s : Slot H) : Pos H (n+2) 5 :=
  place (toLex (row,toLex (toLex (key,right),s)))

theorem pos_lt {r t : Fin 5} {x y : Key H n} {b c : Bool} {s u : Slot H} :
    pos r x b s < pos t y c u ↔ r < t ∨ r = t ∧
    (x < y ∨ x = y ∧ (b < c ∨ b = c ∧ s < u)) := by
  simp only [pos,place_strict.lt_iff_lt,Prod.Lex.lt_iff,ofLex_toLex,toLex.injective.eq_iff,
    Prod.mk.injEq]
  tauto

variable [LinearOrder C] {F : Fin (n+1) → C → Prop}

/-- Heterogeneous groups at fixed positions, allowing a restricted carrier. -/
def vector (w : List C) (len : w.length = n+1)
    (valid : ∀ i : Fin (n+1), F i (w[i.val]'(len.symm ▸ i.isLt))) :
    Lex (∀ i, {x // F i x}) := toLex fun i => ⟨_,valid i⟩

theorem vector_lt {u v : List C} {lu : u.length = n+1} {lv : v.length = n+1}
    {hu : ∀ i : Fin (n+1), F i (u[i.val]'(lu.symm ▸ i.isLt))}
    {hv : ∀ i : Fin (n+1), F i (v[i.val]'(lv.symm ▸ i.isLt))} :
    vector u lu hu < vector v lv hv ↔ u < v := by
  rw [List.lt_iff_exists,or_iff_right (by rintro ⟨_,l⟩; omega)]
  constructor
  · rintro ⟨i,e,l⟩
    exact ⟨i.val,lu.symm ▸ i.isLt,lv.symm ▸ i.isLt,fun j h =>
      congrArg Subtype.val (e ⟨j,h.trans i.isLt⟩ h),l⟩
  rintro ⟨i,a,_,e,l⟩
  exact ⟨⟨i,lu ▸ a⟩,fun j h => Subtype.ext (e _ h),l⟩

abbrev Band (j : C → Fin (n+1)) (i : Fin (n+1)) :=
  {u : List C // Desc u ∧ ∀ c ∈ u, (j c).val = n - i.val}

theorem group_band (j : C → Fin (n+1)) (w : List C) (d : Desc w)
    (k i : ℕ) (hi : i < k) (l : i < (groups j w k).length) :
    Desc (groups j w k)[i] ∧ ∀ c ∈ (groups j w k)[i], (j c).val = k-1-i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => exact ⟨List.Pairwise.filter _ d,
        fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
    | succ i =>
      simp only [groups,List.length_cons,List.getElem_cons_succ] at l ⊢
      rw [show k+1-1-(i+1) = k-1-i by omega]
      exact ih _ (by omega) (by omega)

def grouped (j : C → Fin (n+1)) (w : List C) (d : Desc w) : Lex (∀ i, Band j i) :=
  vector (F := fun i u => Desc u ∧ ∀ c ∈ u, (j c).val = n-i.val)
    (groups j w (n+1)) (group_shape j w _ d).1 (fun i => group_band j w d _ _ i.isLt _)

theorem grouped_lt {j : C → Fin (n+1)} (mono : Monotone j) {u v : List C}
    {hu : Desc u} {hv : Desc v} : grouped j u hu < grouped j v hv ↔ u < v :=
  vector_lt.trans (groups_lt_iff j mono hu hv)

variable {j : C → Fin (n+1)} (A : ∀ i, LocalOrder H (Band j i))

/-- The entire prefix is normalized before any filtering. -/
def keyOf (w : List C) : Key H n := price A closed (grouped j (ν w) (desc_ν w))

theorem keyOf_lt (mono : Monotone j) {u v : List C} :
    keyOf closed A u < keyOf closed A v ↔ ν u < ν v :=
  (price_strict A closed).lt_iff_lt.trans (grouped_lt mono)

theorem cursor_price (mono : Monotone j) (src q : List C) (i : ℕ)
    (hq : Desc q) (hi : i < src.length) : i < cursor src q ↔
    keyOf closed A (src.take (i+1)) ≤ price A closed (grouped j q hq) := by
  rw [skip_donor_iff src q i hq hi,← not_lt,← not_lt,keyOf,(price_strict A closed).lt_iff_lt]
  exact not_congr (grouped_lt mono).symm

end
end R5WClock
