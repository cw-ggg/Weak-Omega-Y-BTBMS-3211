import R4ValidityCofinal
import StackE

/-! Strict bounds on complete relative keys at arbitrary addresses. -/
set_option autoImplicit false
namespace R5WColors
open BTBMS BTBMS.Scan BTBMS.Closure
open TBMSY.BTBMS.NER Relation

def pair (r : Nat) : Column := [(r, .empty), (r, .empty)]
def stack (r m : Nat) : Forest := .node (List.replicate m (pair r))
def cap (m : Nat) : Key := relKey 0 (stack 0 m)
def top (n : Nat) : Forest := .node [[], [(0, stack 1 (n+1))]]

theorem stack_key (r m : Nat) : relKey r (stack r m) = cap m := by
  simp [cap, stack, relKey, Tree.map, treeMapCols_eq_map, List.map_replicate,
    pair, Tree.mapCol, Tree.empty]

theorem enc_top (n : Nat) : R4Validity.enc (top n) = WeakE.Fn n := by
  simp only [top, stack, R4Validity.enc_node, List.map_replicate, List.map_cons, List.map_nil,
    R4Validity.col, R4Validity.cell, pair, R4Validity.enc_empty]
  rfl

theorem top_std (n : Nat) : IsStd (top n) := by
  rw [R4Validity.std_iff, enc_top]; exact WeakE.generatedFn n

def Bounded (m : Nat) (E : Forest) : Prop :=
  spxAll (fun r c => ∀ x ∈ c, relKey r x.2 < cap m) 0 E

theorem Bounded.entry {m : Nat} {A : Forest} (h : Bounded m A)
    {e : EntryAddr} {x : Nat × Forest} (hx : A.entryAt e = some x) :
    relKey (e.col.num 0) x.2 < cap m := by
  obtain ⟨c, hc, hi⟩ := Tree.colAt_of_entryAt hx
  exact h _ _ hc x (List.mem_of_getElem? hi)

private theorem from_entries {m : Nat} {A : Forest}
    (h : ∀ e x, A.entryAt e = some x → relKey (e.col.num 0) x.2 < cap m) : Bounded m A := by
  intro c col hc x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  exact h ⟨c,i⟩ x (by simp [Tree.entryAt, hc, hi])

/-- Only route containers may reach the bound. All their copies decrease. -/
theorem ordinary {A B : Forest} {n m : Nat} {sd : StopData} (hL : InL A)
    (hk : stepKind A = some .ordinary) (hB : expand A n = some B) (hs : stopData A = some sd)
    (h : ∀ e x, A.entryAt e = some x → relKey (e.col.num 0) x.2 < cap m ∨
      relKey (e.col.num 0) x.2 = cap m ∧ e.heightPath <+: sd.col.path) : Bounded m B := by
  obtain ⟨rd, hr⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary hk)
  have pure {e : EntryAddr} {x : Nat × Forest} (hx : A.entryAt e = some x)
      (off : ¬e.heightPath <+: sd.col.path) : relKey (e.col.num 0) x.2 < cap m :=
    (h e x hx).resolve_right (fun p => off p.2)
  have f (j : Nat) : kappa sd.r (period sd) j (cap m) = cap m :=
    kappa_fix _ _ _ 0 (Nat.zero_le _) _
  have moved {e : EntryAddr} {x : Nat × Forest} (hx : A.entryAt e = some x)
      (onR : e.heightPath <+: sd.col.path) {j : Nat} (hj : j ≤ n)
      (loc : j = 0 ∨ sd.r ≤ e.col.num 0) :
      relKey (e.col.num 0 + j * period sd) (replaceAt sd.r (j * period sd) (zs_E3 A sd rd n j)
        (sd.depth - e.col.path.length - 1) x.2) < cap m := by
    have old := (h e x hx).elim le_of_lt (fun eq => eq.1.le)
    have u := (kappa_strictMono sd.r (period sd) j).monotone old
    rw [f, kappa_eq_E3 _ _ _ _ loc] at u
    exact lt_of_lt_of_le ((keyWord_lt_iff_D3 _ _).mp (lt_of_firstDec_E3
      (firstDec_keyWord_E3 _ (routeFD_E3 hL hs hr hx onR hj)))) u
  apply from_entries
  intro e' y hy
  rcases ord_entry_origin_E3 hL hk hB hs hr hy with ⟨-, off, hx⟩ | ⟨onR, x, hx, rfl⟩ |
      ⟨-, e, j, hj, ⟨-, loc, -⟩, x, hx, -, hnum, orig⟩
  · exact pure hx off
  · have u := moved hx onR (Nat.zero_le n) (.inl rfl)
    rw [Nat.zero_mul, Nat.add_zero, replaceAt_zero_E3] at u
    exact u
  · rw [hnum]
    rcases orig with ⟨off, he⟩ | ⟨onR, he⟩
    · have u := kappa_strictMono sd.r (period sd) j (pure hx off)
      rw [f, kappa_eq_E3 _ _ _ _ (.inr loc)] at u
      rw [he]; exact u
    · rw [he]; exact moved hx onR hj (.inr loc)

private theorem special {A B : Forest} {n m : Nat} (hL : InL A)
    (hk : stepKind A = some .special) (hB : expand A n = some B) (h : Bounded m A) :
    Bounded m B := by
  obtain ⟨π, G, cs, P, p, Fl, N, hp, hg, hc, hn, -, rfl⟩ := spx_special_shape hL hk hB
  have ha : A.colAt ⟨π, cs.length⟩ = some (P ++ [(p, Fl)]) := by simp [Tree.colAt, hg, hc]
  unfold Bounded at h ⊢
  refine (spxAll_replace (fun u v => u ≤ v) ?_ (fun ys zs q _ _ => spx_le_last ys zs q)
    ?_ π A G cs 0 hp hg hc h ?_ ?_).1
  · intro t
    apply spx_le_lastCol
    have ht := (Forest.le_iff_cmp _ _).mp (special_col_lt_D3 P p Fl hn N).le
    simpa only [Tree.cmp, Tree.cmpCols, spx_then_eq] using ht
  · intro r zs q u v le old x hx
    rcases List.mem_append.mp hx with h₁ | h₂
    · exact old x (List.mem_append_left _ h₁)
    · obtain rfl := List.mem_singleton.mp h₂
      exact lt_of_le_of_lt (show relKey r v ≤ relKey r u from
        le_of_not_gt (fun hh => le.not_gt ((relKey_lt_iff _ _ _).mp hh))) (old (q,u) (by simp))
  · intro x hx
    rcases spx_mem_special hx with h₁ | rfl
    · exact h _ _ ha x (List.mem_append_left _ h₁)
    · exact lt_trans ((relKey_lt_iff _ _ _).mpr (spx_dropLast_lt hn)) (h _ _ ha (p,Fl) (by simp))
  · intro x hx
    rcases spx_mem_special hx with h₁ | rfl
    · exact spxAll_height h ha x (List.mem_append_left _ h₁)
    · exact spxAll_dropLast (spxAll_height h ha (p,Fl) (by simp))

theorem Bounded.expand {A B : Forest} {n m : Nat} (h : Bounded m A) (hL : InL A)
    (hB : BTBMS.expand A n = some B) : Bounded m B := by
  by_cases he : A = Tree.empty
  · subst A; rw [expand_empty] at hB; cases hB; exact h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome he hL.1 hL.2.1)
  cases k with
  | deletion => rw [expand_deletion hk] at hB; cases hB; exact spxAll_dropLast h
  | special => exact special hL hk hB h
  | ordinary =>
    obtain ⟨sd, hs⟩ := Option.isSome_iff_exists.mp (stopData_of_stepKind hk (by decide))
    exact ordinary hL hk hB hs (fun _ _ hx => .inl (h.entry hx))

end R5WColors
