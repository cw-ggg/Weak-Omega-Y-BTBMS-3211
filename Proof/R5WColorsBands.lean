import R5WColorsPath

set_option autoImplicit false
namespace R5WColors
open BTBMS BTBMS.Scan BTBMS.Closure

theorem cap_strict : StrictMono cap := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [cap, cap, relKey_lt_iff, stack, stack, List.replicate_succ']
  have h := spx_cmpCols_append (List.replicate n (pair 0)) [] [pair 0]
  rw [List.append_nil] at h
  rw [Forest.lt_iff_cmp, Tree.cmp, h]; rfl

/-- The highest threshold reached, truncated to the allocated indices.
`band_bounds` rules out truncation on the actual strict descendant domain. -/
noncomputable def band : (n : Nat) → Key → Fin (n+1)
  | 0, _ => 0
  | n+1, K => if cap (n+1) ≤ K then Fin.last (n+1) else (band n K).castSucc

theorem band_lo (n : Nat) (K : Key) : cap (band n K).val ≤ K := by
  induction n with
  | zero =>
    change (Tree.empty : Key) ≤ K
    obtain ⟨cs⟩ := K
    cases cs with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt (by rw [Key.lt_iff_keyCmp]; rfl)
  | succ n ih =>
    rw [band]; split
    · assumption
    · exact ih

theorem band_bounds {n : Nat} {K : Key} (h : K < cap (n+1)) :
    cap (band n K).val ≤ K ∧ K < cap ((band n K).val + 1) := by
  refine ⟨band_lo _ _, ?_⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [band]; split
    · exact h
    · exact ih (lt_of_not_ge (by assumption))

theorem band_mono (n : Nat) : Monotone (band n) := by
  intro K L le
  by_contra! ht
  have hl : L < cap (n+1) := by
    cases n with
    | zero => exact False.elim (by omega)
    | succ n =>
      by_contra! big
      rw [band, if_pos ((cap_strict (Nat.lt_succ_self _)).le.trans big)] at ht
      exact (Fin.le_last _).not_gt ht
  exact (band_bounds hl).2.not_ge ((cap_strict.monotone (show (band n L).val + 1 ≤
    (band n K).val from ht)).trans ((band_lo _ _).trans le))

/-- Between successive pure keys the first `j` columns are literally double bare. -/
theorem between {r j : Nat} {H : Forest} (lo : stack r j ≤ H) (hi : H < stack r (j+1)) :
    ∃ T : Forest, H.cols = List.replicate j (pair r) ++ T.cols ∧ T < stack r 1 := by
  induction j generalizing H with
  | zero => exact ⟨H, rfl, hi⟩
  | succ j ih =>
    obtain ⟨cs⟩ := H
    rw [Forest.le_iff_cmp, stack, List.replicate_succ, Tree.cmp] at lo
    rw [Forest.lt_iff_cmp, stack, List.replicate_succ, Tree.cmp] at hi
    cases cs with
    | nil => exact False.elim (lo rfl)
    | cons c cs =>
      rw [Tree.cmpCols] at lo hi
      have eq : c = pair r := by
        apply Tree.eq_of_cmpCol_eq compare
        rw [Tree.cmpCol_eq_swap compare c] at hi ⊢
        cases he : Tree.cmpCol compare (pair r) c with
        | lt => rw [he] at hi; cases hi
        | eq => rfl
        | gt => rw [he] at lo; exact False.elim (lo rfl)
      subst c
      rw [Tree.cmpCol_self] at lo hi
      obtain ⟨T, hT, ht⟩ := ih (H := .node cs) lo hi
      exact ⟨T, by rw [List.replicate_succ]; exact congrArg (pair r :: ·) hT, ht⟩

/-- All of the suffix is kept, including the second height, later slots and body. -/
def SmallRoot (r : Nat) (c : Column) : Prop :=
  c = [(r,.empty)] ∨ ∃ q H rest, q < r ∧ c = (r,.empty) :: (q,H) :: rest

private theorem small {r p : Nat} {H : Forest} {rest : Column} {cs : List Column}
    (hp : r ≤ p) (h : Tree.node (((p,H) :: rest) :: cs) < stack r 1) :
    SmallRoot r ((p,H) :: rest) := by
  change Tree.cmpCols compare (((p,H) :: rest) :: cs) [[(r,.empty),(r,.empty)]] = .lt at h
  rw [Tree.cmpCols, Tree.cmpCol] at h
  obtain rfl | lt := hp.eq_or_lt
  · rw [spx_compare_self] at h
    obtain ⟨hc⟩ := H
    cases hc
    case cons => cases h
    cases rest with
    | nil => exact .inl rfl
    | cons y ys =>
      obtain ⟨q,G⟩ := y
      rw [Tree.cmpCol] at h
      rcases lt_trichotomy q r with l | rfl | g
      · exact .inr ⟨_,_,_,l,rfl⟩
      · rw [spx_compare_self] at h
        obtain ⟨gs⟩ := G
        cases gs with
        | cons _ _ => cases h
        | nil => cases ys <;> cases cs <;> cases h
      · rw [Nat.compare_eq_gt.mpr g] at h; cases h
  · rw [Nat.compare_eq_gt.mpr lt] at h; cases h

/-- A visible physical decomposition at any address. -/
theorem physical {n : Nat} {E : Forest} (h : Bounded (n+1) E) (hi : CondI E)
    {e : EntryAddr} {x : Nat × Forest} (hx : E.entryAt e = some x) :
    let r := e.col.num 0
    let j := band n (relKey r x.2)
    ∃ cs, x.2.cols = List.replicate j.val (pair r) ++ cs ∧
      (cs = [] ∨ ∃ c t, cs = c :: t ∧ SmallRoot r c) := by
  let r := e.col.num 0
  obtain ⟨l,u⟩ := band_bounds (h.entry hx)
  rw [← stack_key r] at l u
  obtain ⟨T, eq, ht⟩ := between (le_of_not_gt (fun g => l.not_gt ((relKey_lt_iff _ _ _).mpr g)))
    ((relKey_lt_iff _ _ _).mp u)
  refine ⟨T.cols, eq, ?_⟩
  obtain ⟨cs⟩ := T
  cases cs with
  | nil => exact .inl rfl
  | cons c cs =>
    have hc : c ∈ x.2.cols := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨col, hcol, hidx⟩ := Tree.colAt_of_entryAt hx
    obtain ⟨p,H,rest,rfl,hp⟩ := (spx_condI_iff _).mp hi e.col col hcol x
      (List.mem_of_getElem? hidx) (fun he => by rw [he] at hc; cases hc) c hc
    exact .inr ⟨_,_,rfl,small hp ht⟩

theorem band_cap {n j : Nat} (le : j ≤ n) : (band n (cap j)).val = j := by
  obtain ⟨lo, hi⟩ := band_bounds (cap_strict (Nat.lt_succ_of_le le))
  exact le_antisymm (cap_strict.le_iff_le.mp lo) (Nat.le_of_lt_succ (cap_strict.lt_iff_lt.mp hi))

end R5WColors
