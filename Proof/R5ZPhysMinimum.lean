import R5ZPhysNeed
import R5ZPhysBTClose

/-! 被截断的本列只有最低后体。用右边真实首孩子的较高付款压住它。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {p z x i j : ℕ} {a c u : Column} {R T : Row Key} {V U Q : List Key}

theorem higher_bill (early : ∀ a ∈ R, a.1 < p) (lt : V < U) (T : Row Key) :
    tokens (bill p V ++ R) < tokens (bill p U ++ T) := by
  induction V generalizing U with
  | nil =>
    cases U with
    | nil => exact (lt_irrefl _ lt).elim
    | cons y U =>
      cases R with
      | nil => exact List.nil_lt_cons _ _
      | cons x R => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (early x List.mem_cons_self)))
  | cons a V ih =>
    cases U with
    | nil => exact (List.not_lt_nil _ lt).elim
    | cons b U =>
      rcases List.cons_lt_cons_iff.mp lt with h|⟨rfl,h⟩
      · exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,h⟩))
      exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih h⟩)

theorem over_bill (sorted : Noninc (tokens R)) (high : Over R p Q) :
    ∃ U, bill p U <+: R ∧ Q < U := by
  obtain ⟨k,a,lt⟩ := high
  let U := keys (R.take (k+1))
  have e : bill p U = R.take (k+1) := by
    unfold U
    rw [bill,keys,List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x u
    obtain ⟨y,g⟩ := List.mem_iff_getElem?.mp u
    have len := (List.getElem?_eq_some_iff.mp g).1
    rw [List.length_take] at len
    rw [List.getElem?_take_of_lt (by omega)] at g
    have s := a y (by omega)
    rw [PhysBT.parent,g,Option.map_some,Option.some.injEq] at s
    exact Prod.ext s.symm rfl
  have pre : bill p U <+: R := by rw [e];exact List.take_prefix _ _
  refine ⟨U,pre,?_⟩
  have h := bill_sorted sorted pre
  rw [← nu_of_noninc h]
  simp only [U,keys,List.map_take]
  exact lt

theorem high_shift (start : x ≤ z) (sorted : Noninc (tokens (priceRow (x+1) a)))
    (high : Over (priceRow (x+1) a) x Q) :
    ∃ U, bill z U <+: priceRow (z+1) (move x (z-x) a) ∧ Q < U := by
  obtain ⟨U,⟨D,e⟩,lt⟩ := over_bill sorted high
  have inc : U ≤ fees x (z-x) U := by
    apply pointwise
    intro i b g
    exact ⟨_,by rw [fees,List.getElem?_map,g];rfl,key_le_kappa_G6 x (z-x) 1 b⟩
  refine ⟨_,⟨moved x (z-x) D,?_⟩,lt.trans_le inc⟩
  have eq := moved_inner (z-x) (Nat.le_succ x) a
  rw [show x+1+(z-x) = z+1 by omega] at eq
  unfold PhysBT.row at eq
  rw [eq,← e,moved,List.map_append]
  simp [bill,fees,stepSlot,shiftVal,Function.comp_def,Nat.add_sub_of_le start]

theorem short_early (z : ℕ) (old : ∀ a ∈ R, a.1 < z) : ∀ a ∈ shortRest z R, a.1 < z := by
  intro a u
  obtain ⟨k,l,rfl⟩ := List.getElem_of_mem u
  have lt : k < R.length := by rwa [short_length] at l
  have e := old _ (List.getElem_mem lt)
  simp only [shortRest,List.getElem_modify]
  split
  · rw [floorLast]; split <;> exact e
  exact e

theorem next_row {b : Column} (v : nextMin z c = some b) :
    ∃ j, mark (priceRow z c) = some j ∧ priceRow (z+1) b = minRow z c j := by
  simp only [nextMin] at v
  cases m : mark (priceRow z c) with
  | none => rw [m] at v;contradiction
  | some j =>
    simp only [m] at v
    split at v
    · contradiction
    cases v
    exact ⟨_,rfl,min_relative _ _ m⟩

theorem first_mark (m : mark R = some j) (marked : unpaid R i = true) : j ≤ i := by
  obtain ⟨_,u,_,e,g⟩ := List.find?_eq_some_iff_getElem.mp m
  rw [List.getElem_range] at e
  subst j
  by_contra! w
  have h := g i w
  rw [List.getElem_range,marked] at h;contradiction

theorem single_price (z : ℕ) (a b : Column) :
    forest [a] < forest [b] ↔ tokens (priceRow z a) < tokens (priceRow z b) := by
  rw [price_lt,forest,forest,board_lt,board,board]
  simp only [List.map_cons,List.map_nil,List.cons_lt_cons_iff,lt_self_iff_false,and_false,or_false]

theorem cut_min (start : x ≤ z) (well : ∀ a ∈ c, a.1 < z)
    (sorted : Noninc (tokens (priceRow (x+1) a))) (high : Over (priceRow (x+1) a) x Q)
    (range : ∀ j, mark (priceRow z c) = some j → due (priceRow z c) j ≤ Q) (tail : Stack) :
    forest (closeLevel z c) ≤ shift x (z-x) (forest (a::tail)) := by
  obtain ⟨U,⟨D,t⟩,lt⟩ := high_shift start sorted high
  rw [close_eq]
  cases v : nextMin z c with
  | none => exact empty_le_D3 _
  | some b =>
    obtain ⟨j,m,r⟩ := next_row v
    change forest (b :: _) ≤ forest (move x (z-x) a :: _)
    refine le_of_lt (head_lt ?_ _ _)
    rw [single_price (z+1),r,← t,minRow]
    apply higher_bill _ ((range _ m).trans_lt lt)
    apply short_early
    intro a u
    obtain ⟨y,mw,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop u)
    exact well y mw

theorem cut_marked (start : x ≤ z) (well : Earlier z c)
    (sorted : Noninc (tokens (priceRow (x+1) a))) (high : Over (priceRow (x+1) a) x Q)
    (marked : unpaid (priceRow z c) i = true) (l : due (priceRow z c) i = Q) (tail : Stack) :
    forest (closeLevel z c) ≤ shift x (z-x) (forest (a::tail)) := by
  apply cut_min start well sorted high _ tail
  intro j m
  exact (cutQuery_mono _ (Nat.succ_le_succ (first_mark m marked))).trans_eq l

end R5Z.Phys
