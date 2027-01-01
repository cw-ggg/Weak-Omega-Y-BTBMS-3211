import R5ZSelfReverseProduct
/-! 每一对验史只需在某一坐标严格下降，允许普通小标记和真实取支。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfReverse
open OneY.Numeric OneY.Normalization
open OneY.Normalization.Machine (normalizeLarge)
open R5WReselectReview (Cut)
open R5ZFullPairRank.Height (relation)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {n : ℕ} {s : ZeroY.Expr}

abbrev Tag := Cut ⊕ ZeroY.Expr

def allowed (n : ℕ) (s : ZeroY.Expr) : Tag → Prop
  | .inl x => x.val.val < (slim n).val.val
  | .inr y => ExpansionPath s y

def down : Tag → Tag → Prop
  | .inl x,.inl y => x.val.val < y.val.val
  | .inr x,.inr y => ZeroY.ExprLt (normalizeLarge x) (normalizeLarge y)
  | _,_ => False

def Tracks {A : Type} (r : A → A → Prop) (n : ℕ) (s : ZeroY.Expr) :=
  ∃ (d : ℕ) (a : A → Fin d → Tag),
    (∀ x i, allowed n s (a x i)) ∧
    ∀ x y, r x y → ∃ i, down (a x i) (a y i)

def Routes (n : ℕ) := Tracks (relation (screen n).order) n

def charge : Tag → Mixed.O
  | .inl x => R x
  | .inr y => rank y

theorem drop {u v : Tag} (h : down u v) : charge u < charge v := by
  cases u <;> cases v
  · exact (R5TriProbe.compare _ _).mpr h
  · contradiction
  · contradiction
  exact (Machine.normalizeLarge_lt _ _).mp h

variable {A : Type} {r : A → A → Prop} [IsWellOrder A r]

theorem force_for (wide : R (gate n) ≤ type r) (a : Tracks r n s) : R (gate n) ≤ rank s := by
  obtain ⟨d,f,p,h⟩ := a
  let b := max (R (slim n)) (Order.succ (rank s))
  have k (t : Tag) (l : allowed n s t) : charge t < b := by
    cases t with
    | inl u => exact ((R5TriProbe.compare _ _).mpr l).trans_le (le_max_left _ _)
    | inr v => exact (Order.lt_succ_iff.mpr (path_le l)).trans_le (le_max_right _ _)
  have q := Mixed.product (r:=r) (fun x i => charge (f x i)) (fun _ => b)
    (fun x i => k _ (p x i)) (by
      intro x y l;obtain ⟨i,e⟩ := h x y l;exact ⟨i,drop e⟩)
  have q := wide.trans q
  by_contra! u
  have c := isPrincipal_add_omega0_opow (R (gate n))
  rw [fixed] at c
  have ub : b < R (gate n) := max_lt (space _) (by rw [Order.succ_eq_add_one];exact c u (R5Z.Letter.above_one (fixed _)))
  have cost := Mixed.small (m:=d) (f:=fun _ => b) (a:=R (gate n)) (fun _ => ub.trans_eq (fixed _).symm)
  exact q.not_gt (((opow_lt_opow_iff_right one_lt_omega0).mpr (cost.trans_eq (fixed n))).trans_eq (fixed n))

theorem supply_for (a : type r ≤ rank s) : Tracks r n s := by
  choose g p e using fun x : A => rank_interval s _ ((typein_lt_type r x).le.trans a)
  refine ⟨1,fun x _ => .inr (g x),fun x _ => p x,fun x y l => ⟨0,?_⟩⟩
  apply (Machine.normalizeLarge_lt _ _).mpr
  rw [e,e];exact (typein_lt_typein r).mpr l

theorem force (a : Routes n s) : R (gate n) ≤ rank s := by
  letI : IsWellOrder _ (relation (screen n).order) := (screen n).order.wo
  exact force_for (r:=relation (screen n).order) (exact_order n).ge a

theorem supply (h : R (gate n) ≤ rank s) : Routes n s := by
  letI : IsWellOrder _ (relation (screen n).order) := (screen n).order.wo
  exact supply_for (r:=relation (screen n).order) ((exact_order n).trans_le h)

theorem routes_iff : Routes n s ↔ R (gate n) ≤ rank s := ⟨force,supply⟩
end
end R5ZSelfReverse
