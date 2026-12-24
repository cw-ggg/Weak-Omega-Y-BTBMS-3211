import R5WColorsBands
import R4ReverseColors

/-! The native two-cursor scan and normalized, fixed-length colour vectors. -/
set_option autoImplicit false
namespace R5WColors
open BTBMS BTBMS.Scan BTBMS.Closure R4ReverseColors
open TBMSY.BTBMS.NER Relation
noncomputable section

/-- The complete physical heights at a column. -/
def row (r : Nat) (c : Column) := c.map fun x => relKey r x.2

def Below (n : Nat) (w : List Key) := ∀ K ∈ w, K < cap (n+1)

theorem Bounded.row {n : Nat} {E : Forest} (h : Bounded (n+1) E)
    {c : ColAddr} {l : Column} (hl : E.colAt c = some l) : Below n (R5WColors.row (c.num 0) l) := by
  intro K hk
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
  exact h c l hl x hx

/-- Normalize the whole word before filtering. Missing bands remain in place. -/
def slots (n : Nat) (w : List Key) : List (List Key) := groups (band n) (nu w) (n+1)

theorem slots_length (n : Nat) (w : List Key) : (slots n w).length = n+1 :=
  (group_shape _ _ _ (nu_noninc w)).1

theorem slots_lt {n : Nat} {u v : List Key} : slots n u < slots n v ↔ nu u < nu v :=
  groups_lt_iff _ (band_mono n) (nu_noninc _) (nu_noninc _)

theorem slots_le {n : Nat} {u v : List Key} : slots n u ≤ slots n v ↔ nu u ≤ nu v := by
  rw [← not_lt, ← not_lt, slots_lt]

theorem slots_eq {n : Nat} {u v : List Key} : slots n u = slots n v ↔ nu u = nu v := by
  rw [le_antisymm_iff, le_antisymm_iff (a := nu u), slots_le, slots_le]

def slot (n : Nat) (w : List Key) (i : Fin (n+1)) :=
  (slots n w)[i.val]'(by rw [slots_length]; exact i.isLt)

private theorem group_get (n : Nat) (w : List Key) (k i : Nat) (hi : i < k)
    (h : i < (groups (band n) w k).length) :
    (groups (band n) w k)[i] = w.filter (fun x => decide ((band n x).val = k-1-i)) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [groups, List.length_cons, List.getElem_cons_succ] at h ⊢
      rw [ih i (by omega) (by omega), show k-1-i = k+1-1-(i+1) by omega]

theorem slot_eq (n : Nat) (w : List Key) (i : Fin (n+1)) :
    slot n w i = (nu w).filter (fun x => decide ((band n x).val = n-i.val)) :=
  group_get _ _ _ _ i.isLt _

theorem slot_shape {n : Nat} {w : List Key} (hw : Below n w) (i : Fin (n+1)) :
    Noninc (slot n w i) ∧ ∀ K ∈ slot n w i,
      K ∈ w ∧ cap (n-i.val) ≤ K ∧ K < cap (n-i.val+1) := by
  rw [slot_eq]
  refine ⟨List.Pairwise.filter _ (nu_noninc _), ?_⟩
  intro K hk
  obtain ⟨mem,eq⟩ := List.mem_filter.mp hk
  have h := (Scan.nu_sublist _).subset mem
  rw [← of_decide_eq_true eq]
  exact ⟨h, band_bounds (hw K h)⟩

/-- No monotonicity assumption on source or query, including before `scanCount`. -/
theorem scan_iff {src q : List Key} {i : Nat} (n : Nat) (hi : i < src.length) :
    i < scanCount src q ↔ slots n (src.take (i+1)) ≤ slots n q := by
  rw [cursor_eq_scanCount, ← cursor_nu src q, slots_le]
  constructor
  · intro h
    exact (cutQuery_mono src h).trans (cursor_spec src _ (nu_noninc q)).1
  · intro h
    exact le_cursor_of_cutQuery_le (nu_noninc q) hi h

theorem root_iff (n : Nat) (r t : Nat) (source tail : Column) {i : Nat} (hi : i < source.length) :
    i < rootAppendingStart source r tail t ↔
    slots n ((row r source).take (i+1)) ≤ slots n (row t tail.dropLast) :=
  scan_iff n (by simpa [row] using hi : i < (row r source).length)

/-- Nonempty steps suffice. The bound holds simultaneously at all addresses and cuts. -/
theorem all_slots {n : Nat} {x : TBMS.Native.Expr} (p : TransGen Raw.Step x (WeakE.Fn n)) :
    ∃ E, R4Validity.enc E = x ∧ IsStd E ∧ Bounded (n+1) E ∧
      ∀ c l, E.colAt c = some l → ∀ k (i : Fin (n+1)),
      let w := (row (c.num 0) l).take k
      Noninc (slot n w i) ∧ ∀ K ∈ slot n w i,
        K ∈ w ∧ cap (n-i.val) ≤ K ∧ K < cap (n-i.val+1) := by
  obtain ⟨E,he,hs,hb⟩ := descendants p
  exact ⟨_,he,hs,hb, fun _ _ hl k i => slot_shape
    (fun K h => hb.row hl K (List.take_subset k _ h)) i⟩

private theorem diff {α : Type} [LinearOrder α] {xs ys : List α}
    (l : xs < ys) (e : xs.length = ys.length) :
    ∃ (i : Nat) (ix : i < xs.length) (iy : i < ys.length),
      (∀ j, (hj : j < i) → xs[j]'(hj.trans ix) = ys[j]'(hj.trans iy)) ∧ xs[i] < ys[i] := by
  change List.Lex (· < ·) xs ys at l
  induction l with
  | nil => simp at e
  | rel h => exact ⟨0, by simp, by simp, fun _ hj => by omega, h⟩
  | cons _ ih =>
    obtain ⟨i,ix,iy,eq,l⟩ := ih (by simpa using e)
    refine ⟨i+1, Nat.succ_lt_succ ix, Nat.succ_lt_succ iy, ?_, l⟩
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact eq j (Nat.lt_of_succ_lt_succ hj)

theorem first_diff {n : Nat} {u v : List Key} (l : nu u < nu v) :
    ∃ i : Fin (n+1), (∀ j < i, slot n u j = slot n v j) ∧ slot n u i < slot n v i := by
  obtain ⟨i,iu,_,eq,lt⟩ := diff ((slots_lt (n := n)).mpr l) (by rw [slots_length, slots_length])
  exact ⟨⟨i,by rwa [slots_length] at iu⟩, fun j hj => eq j.val hj, lt⟩

variable {α : Type} [LinearOrder α] {n : Nat}

/-- Same index type and lexicographic order as the clock's colour field. -/
def digits (price : Fin (n+1) → List Key → α) (w : List Key) : Lex (Fin (n+1) → α) :=
  toLex (fun i => price i (slot n w i))

/-- Only values actually used in the same coordinate need a price comparison. -/
def PricesOn (S : List Key → Prop) (price : Fin (n+1) → List Key → α) : Prop :=
  ∀ u v, S u → S v → ∀ i, slot n u i < slot n v i → price i (slot n u i) < price i (slot n v i)

variable {S : List Key → Prop} {price : Fin (n+1) → List Key → α} {u v : List Key}

theorem digits_lt (h : PricesOn S price) (hu : S u) (hv : S v) :
    digits price u < digits price v ↔ nu u < nu v := by
  have go : ∀ a b, S a → S b → nu a < nu b → digits price a < digits price b := by
    intro a b ha hb l
    obtain ⟨i,eq,t⟩ := first_diff (n := n) l
    exact ⟨i,fun j hj => congrArg (price j) (eq j hj), h _ _ ha hb _ t⟩
  refine ⟨fun l => ?_, go u v hu hv⟩
  rcases lt_trichotomy (nu u) (nu v) with lt | eq | gt
  · exact lt
  · have e : digits price u = digits price v := by simp only [digits, slot_eq, eq]
    exact (l.ne e).elim
  · exact (l.not_ge (go _ _ hv hu gt).le).elim

theorem digits_scan (h : PricesOn S price) {i : Nat} (hi : i < u.length)
    (hu : S (u.take (i+1))) (hv : S v) :
    i < scanCount u v ↔ digits price (u.take (i+1)) ≤ digits price v := by
  rw [scan_iff n hi, slots_le, ← not_lt, ← not_lt]
  exact not_congr (digits_lt h hv hu).symm

theorem digits_strict (h : PricesOn S price) {i j : Nat} (lt : i < j) (hj : j ≤ u.length)
    (hi' : S (u.take i)) (hj' : S (u.take j)) : digits price (u.take i) < digits price (u.take j) :=
  (digits_lt h hi' hj').mpr (cutQuery_strictMono lt hj)

/-- Every one of the allocated coordinates occurs, on a genuine nonempty path.
Even the zero coordinate has a singleton whose member is the empty height. -/
theorem realized (n : Nat) (i : Fin (n+1)) :
    ∃ E : Forest, TransGen Raw.Step (R4Validity.enc E) (WeakE.Fn n) ∧
      ∃ c, E.colAt ⟨[],1⟩ = some c ∧ slot n (row 1 c) i = [cap (n-i.val)] := by
  let j := n-i.val
  refine ⟨level j, level_path (Nat.sub_le _ _), [(0,stack 1 j)], rfl, ?_⟩
  change slot n [relKey 1 (stack 1 j)] i = [cap j]
  rw [stack_key, slot_eq, nu_of_noninc (List.pairwise_singleton _ _), List.filter_cons,
    if_pos (decide_eq_true (band_cap (Nat.sub_le _ _)))]
  rfl

/-- Normalization can erase a lower interval completely. -/
theorem erase (n : Nat) :
    slot (n+1) [cap 0,cap 1] (Fin.last (n+1)) = [] ∧
    slot (n+1) [cap 0] (Fin.last (n+1)) = [cap 0] := by
  have e : nu [cap 0,cap 1] = nu [cap 1] :=
    nu_cons_of_lt ⟨_, List.mem_cons_self, cap_strict (by decide)⟩
  simp [slot_eq, e, nu_of_noninc (List.pairwise_singleton _ _)]
  have := band_cap (show 1 ≤ n+1 by omega)
  refine ⟨fun h => ?_, Fin.ext (band_cap (Nat.zero_le (n+1)))⟩
  rw [h] at this; cases this

#print axioms all_slots
#print axioms root_iff
#print axioms digits_scan
#print axioms digits_strict
end
end R5WColors
