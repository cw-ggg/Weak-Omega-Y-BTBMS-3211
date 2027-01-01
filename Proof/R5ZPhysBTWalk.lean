import R5ZPhysBTQuery

/-! 新列中的真路径反推旧列的真路径。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

abbrev Stack := List Column
def read (S : Stack) (p : ℕ) := row p (S[p]?.getD [])

/-- p 至 x 之间每个发送者都按同一询问额从实栈读取。 -/
inductive Walk (S : Stack) (Q : List Key) (x : ℕ) : ℕ → Prop where
  | stop : Walk S Q x x
  | next {p q : ℕ} : q < p → send (read S p) Q = some q → Walk S Q x q → Walk S Q x p

/-- 同出口。余串含实父，末父与余串之间只能是换父或结束。 -/
def Exit (S : Stack) (c : Column) (i x : ℕ) : Prop :=
  let r := row S.length c
  let Q := due r i
  ∃ p, parent r i = some p ∧ p < S.length ∧ Walk S Q x p ∧
    (∀ a ∈ r.drop (i+1), a.1 < x) ∧ r.drop (i+1) = rest (read S x) Q

/-- 早栈留原列，新增区间逐列给前一号，抄入的内列全体改号。 -/
structure Lift (w d : ℕ) (S T : Stack) : Prop where
  size : w < S.length
  len : T.length = S.length + d
  base : ∀ p ≤ w, read T p = read S p ∧ moved w d (read S p) = read S p
  gap : ∀ j < d, ∀ Q, Noninc Q → Q ≤ two → send (read T (w+j+1)) Q = some (w+j)
  inner : ∀ p, w < p → p < S.length → read T (p+d) = moved w d (read S p) ∧
    HostShape w (S[p]?.getD [])

variable {w d x i : ℕ} {S T : Stack} {Q : List Key}

theorem Lift.strip (L : Lift w d S T) (hx : x ≤ w) (n : Noninc Q) (lo : Q ≤ two)
    {j : ℕ} (jle : j ≤ d) (a : Walk T Q x (w+j)) : Walk T Q x w := by
  induction j with
  | zero => exact a
  | succ j ih =>
    generalize eq : w + (j+1) = p at a
    cases a with
    | stop => omega
    | @next q r lt h tail =>
      rw [show p = w+j+1 by omega,L.gap j jle Q n lo,Option.some.injEq] at h
      exact ih (by omega) (h.symm ▸ tail)

theorem Lift.pull_early (L : Lift w d S T) {p : ℕ} (hp : p ≤ w)
    (a : Walk T (fees w d Q) x p) : Walk S Q x p := by
  induction a with
  | stop => exact .stop
  | @next p q lt h _ ih =>
    rw [(L.base p hp).1,← (L.base p hp).2,moved_send] at h
    obtain ⟨r,e,er⟩ := Option.map_eq_some_iff.mp h
    have eq : r = q := (ker_shiftVal_strictMono w d).injective (er.trans (by
      rw [shiftVal,if_neg (by omega)]))
    exact .next lt (eq ▸ e) (ih (by omega))

theorem Lift.pull (L : Lift w d S T) (hx : x ≤ w) (n : Noninc Q)
    {p : ℕ} (hp : p < S.length) (safe : p = w → Q ≤ two)
    (a : Walk T (fees w d Q) x (shiftVal w d p)) : Walk S Q x p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases lt_trichotomy p w with lt | eq | gt
    · rw [shiftVal,if_neg lt.not_ge] at a
      exact L.pull_early lt.le a
    · subst p
      rw [shiftVal,if_pos le_rfl] at a
      have lo : fees w d Q ≤ two := by
        rw [← not_lt,← fees_two w d,fees_lt]; exact not_lt.mpr (safe rfl)
      exact L.pull_early le_rfl (L.strip hx (fees_noninc w d n) lo le_rfl a)
    · generalize eq : shiftVal w d p = v at a
      have vgt : v = p + d := by rw [← eq,shiftVal,if_pos gt.le]
      cases a with
      | stop => omega
      | @next v r lt h tail =>
        obtain ⟨he,shape⟩ := L.inner p gt hp
        rw [vgt,he,moved_send] at h
        obtain ⟨q,b,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [← eq] at lt
        have small := (ker_shiftVal_strictMono w d).lt_iff_lt.mp lt
        refine .next small b (ih q small (small.trans hp) ?_ tail)
        rintro rfl
        exact send_host shape n b

theorem Lift.exit (L : Lift w d S T) (hx : x ≤ w) {c : Column} (shape : HostShape w c)
    (a : Exit T (move w d c) i x) : Exit S c i x := by
  have size := L.size
  simp only [Exit,L.len,moved_inner d size.le,moved_due,moved_parent,moved,← List.map_drop] at a
  obtain ⟨p,e,lt,path,before,tail⟩ := a
  obtain ⟨r,b,rfl⟩ := Option.map_eq_some_iff.mp e
  have lr : r < S.length := by rw [shiftVal] at lt; split at lt <;> omega
  refine ⟨r,b,lr,L.pull hx (cutQuery_noninc _ _) lr ?_ path,?_,?_⟩
  · rintro rfl
    exact host_due shape b
  · intro a m
    have u := before _ (List.mem_map.mpr ⟨a,m,rfl⟩)
    exact (le_shiftVal_D3 w d a.1).trans_lt u
  · apply moved_inj w d
    rw [← moved_rest, (L.base x hx).2, ← (L.base x hx).1]
    exact tail

/-- 一份新匹配只消费同槽旧匹配的比较，恢复的入口时点与原来相同。 -/
theorem Lift.bound (L : Lift w d S T) (hx : x ≤ w) {c : Column} (shape : HostShape w c)
    {A V : Forest} {log : List (List Key × Forest)} (early : ∀ e ∈ log, Early x e.1)
    (old : Exit S c i x → V ≤ shift x (S.length-x) (history A log (due (row S.length c) i)))
    (a : Exit T (move w d c) i x) :
    shift w d V ≤ shift x (T.length-x) (history A log (due (row T.length (move w d c)) i)) := by
  rw [L.len,moved_inner d L.size.le,moved_due,fees,frozen d hx A log early,← gap_comp d hx L.size.le]
  exact shift_le_shift_D3 w d (old (L.exit hx shape a))

end R5Z.PhysBT
