import R5ZPhysBTTransfer

/-! physical_inverse §6 (8) 的三项必查位置。底父链与询问路径分开。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

/-- 第 i 槽仍在同父首段，实际累计已经严格超过 Q。 -/
def Over (r : Row Key) (x : ℕ) (Q : List Key) : Prop :=
  ∃ i, (∀ j ≤ i, parent r j = some x) ∧ Q < due r i

inductive Through (S : Stack) (x : ℕ) (Q : List Key) : ℕ → Prop where
  | first {p : ℕ} : x < p → Over (read S p) x Q → Through S x Q p
  | next {p q : ℕ} : q < p → parent (read S p) 0 = some q → Through S x Q q → Through S x Q p

def Needed (S : Stack) (c : Column) (i x : ℕ) : Prop :=
  let r := row S.length c
  let Q := due r i
  parent r 0 = some x ∨ (∃ p, parent r 0 = some p ∧ p < S.length ∧ Through S x Q p) ∨ ¬Early x Q

variable {w d x i : ℕ} {S T : Stack} {Q : List Key}

theorem parent_back {r : Row Key} (hx : x < w) (h : parent (moved w d r) i = some x) :
    parent r i = some x := by
  rw [moved_parent] at h
  obtain ⟨p,e,a⟩ := Option.map_eq_some_iff.mp h
  have b : p = x := (ker_shiftVal_strictMono w d).injective (a.trans (by rw [shiftVal,if_neg hx.not_ge]))
  exact b ▸ e

theorem over_back {r : Row Key} (hx : x < w) (h : Over (moved w d r) x (fees w d Q)) :
    Over r x Q := by
  obtain ⟨i,a,b⟩ := h
  rw [moved_due,fees_lt] at b
  exact ⟨i,fun j e => parent_back hx (a j e),b⟩

theorem Lift.bottom (L : Lift w d S T) {j : ℕ} (hj : j < d) :
    parent (read T (w+j+1)) 0 = some (w+j) := by
  have b := L.gap j hj [] (by simp [Noninc]) (nil_le_list _)
  rw [send,if_neg (List.not_lt_nil _),g,rest,List.head?_drop,pos,cursor_nil_right] at b
  exact b

theorem Lift.drop_gap (L : Lift w d S T) (hx : x < w) {j : ℕ} (hj : j ≤ d)
    (h : Through T x Q (w+j)) : Through T x Q w := by
  induction j with
  | zero => exact h
  | succ j ih =>
    generalize e : w+(j+1) = p at h
    cases h with
    | first _ over =>
      obtain ⟨i,a,_⟩ := over
      have b := a 0 (Nat.zero_le _)
      rw [← e,← Nat.add_assoc,L.bottom hj,Option.some.injEq] at b
      omega
    | next _ b tail =>
      rw [← e,← Nat.add_assoc,L.bottom hj,Option.some.injEq] at b
      exact ih (by omega) (b.symm ▸ tail)

theorem Lift.through_base (L : Lift w d S T) (hx : x < w) {p : ℕ} (hp : p ≤ w)
    (h : Through T x (fees w d Q) p) : Through S x Q p := by
  induction h with
  | @first p lt a =>
    rw [(L.base p hp).1,← (L.base p hp).2] at a
    exact .first lt (over_back hx a)
  | @next p q lt b _ ih =>
    rw [(L.base p hp).1] at b
    exact .next lt b (ih (lt.le.trans hp))

theorem Lift.through (L : Lift w d S T) (hx : x < w) {p : ℕ} (hp : p < S.length)
    (h : Through T x (fees w d Q) (shiftVal w d p)) : Through S x Q p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases lt_trichotomy p w with lt | eq | gt
    · rw [shiftVal,if_neg lt.not_ge] at h
      exact L.through_base hx lt.le h
    · subst p
      rw [shiftVal,if_pos le_rfl] at h
      exact L.through_base hx le_rfl (L.drop_gap hx le_rfl h)
    · have b := (L.inner p gt hp).1
      rw [← show shiftVal w d p = p+d by rw [shiftVal,if_pos gt.le]] at b
      generalize e : shiftVal w d p = v at h
      cases h with
      | first _ a =>
        rw [← e,b] at a
        exact .first (hx.trans gt) (over_back hx a)
      | next lt a tail =>
        rw [← e,b,moved_parent] at a
        obtain ⟨q,r,rfl⟩ := Option.map_eq_some_iff.mp a
        rw [← e] at lt
        have small := (ker_shiftVal_strictMono w d).lt_iff_lt.mp lt
        exact .next small r (ih q small (small.trans hp) tail)

theorem Lift.needed (L : Lift w d S T) (hx : x < w) {c : Column}
    (a : Needed T (move w d c) i x) : Needed S c i x := by
  have size := L.size
  simp only [Needed,L.len,moved_inner d size.le,moved_due] at a
  rcases a with a | ⟨p,b,h,u⟩ | a
  · exact .inl (parent_back hx a)
  · rw [moved_parent] at b
    obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp b
    have l : q < S.length := by rw [shiftVal] at h; split at h <;> omega
    exact .inr (.inl ⟨q,e,l,L.through hx l u⟩)
  · refine .inr (.inr (fun e => a ?_))
    rw [fees,early_fixed d hx.le e]; exact e

/-- 新目标属于三类必查位置时，只沿用来源处的三类比较。 -/
theorem transfer_needed {A B : Stack} {c a r : Column} {p k n : ℕ} {F V D : Forest} {t : Trail}
    {log : List (List Key × Forest)} (base : Sound (A ++ [c])) (shape : Shaped A.length c)
    (hx : x < A.length) (early : ∀ e ∈ log, Early x e.1)
    (made : (closeLevel A.length c)[i]? = some a) (slot : (p,F) ∈ a)
    (v : View (A.length+(i+1)+1) F t k B r V)
    (old : ∀ (j q : ℕ) G U b H, c[j]? = some (q,G) → View (A.length+1) G t k U b H →
      Exit ((A ++ [c]) ++ U) b n x → Needed ((A ++ [c]) ++ U) b n x →
      Bound x D log ((A ++ [c]) ++ U) b n H)
    (e : Exit (atCopy A c (i+1) B) r n x) (need : Needed (atCopy A c (i+1) B) r n x) :
    Bound x D log (atCopy A c (i+1) B) r n V := by
  rcases supply made slot v with rfl | ⟨j,q,G,U,b,H,m,u,rfl,rfl,rfl⟩
  · exact empty_le_D3 _
  · obtain ⟨s,h⟩ := shape j q G t k U b H m u
    have L := chain_lift base (List.getElem?_eq_some_iff.mp made).choose s
    exact L.bound hx.le h early (fun orig => old j q G U b H m u orig (L.needed hx need)) e

end R5Z.PhysBT
