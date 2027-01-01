import R5ZPhysFirst

/-! 在原生出口的可见早栈中寻找本根同层第一棵，含命中回退。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {c o u v : ColAddr} {i j k p q x : ℕ} {R T : Row Key} {Q : List Key}

theorem nearest_direct (h : InL E) (a : (parents E c)[i]? = some p)
    (path : FPath E c (query E c (i+1)) p x) (d : v.num 0 = x+1)
    (vis : c = v ∨ c.resolve 0 (x+1) = some v) : (parents E v)[0]? = some x := by
  have start : cutStart E c (i+1) = p := by simp [cutStart,a]
  rw [← start] at path
  have l := (List.getElem?_eq_some_iff.mp a).1
  obtain ⟨y,b,g⟩ : ∃ y, (parents E v)[0]? = some y ∧ x ≤ y := by
    rcases vis with rfl|r
    · exact paid_first h (Nat.succ_pos _) l path
    exact span h (Nat.succ_pos _) l path (Nat.lt_succ_self _) r
  have t := (parent_lt h.1 b).trans_eq d
  exact (le_antisymm (Nat.le_of_lt_succ t) g) ▸ b

theorem first_budget (std : IsStd E) (a : (parents E c)[i]? = some p)
    (path : FPath E c (query E c (i+1)) p x) (d : v.num 0 = x+1)
    (vis : c = v ∨ c.resolve 0 (x+1) = some v) : Pays (row E v) x (query E c (i+1)) := by
  have h := std_inL std
  have b := nearest_direct h a path d vis
  rcases path.cases_tail with rfl | ⟨m,_,e⟩
  · exact pays_first std a d b vis
  have lo := FEdge.lt h.1 e
  obtain ⟨w,r,y⟩ := e
  obtain ⟨j,l,k⟩ := f_witness (query_pos a) (cutQuery_noninc _ _) y
  have last : w = v ∨ w.resolve 0 (x+1) = some v := by
    have hi := ColAddr.resolve_lt r
    rcases vis with rfl|r'
    · omega
    rcases (show x+1 ≤ m from lo).eq_or_lt with eq|lt
    · subst m;exact .inl (Option.some.inj (r.symm.trans r'))
    exact .inr ((ColAddr.resolve_of_resolve_lt r lt).trans r')
  apply (pays_first std l d b last).weaken
  rw [boundary_eq_cutQuery,query_eq] at k
  exact le_of_not_gt fun t => k.not_gt ((list_map_lt_iff
    (WithTop.coe_strictMono.strictMonoOn Set.univ) (fun _ _ => trivial) (fun _ _ => trivial)).mpr t)

/-- 从实际含等路径与余槽相同同时得到同层首棵出现和付款下界。 -/
theorem native_budget (std : IsStd E) (a : (parents E c)[i]? = some p)
    (path : FPath E c (query E c (i+1)) p x) (r : c.resolve 0 x = some o)
    (eq : (row E c).drop (i+1) = rest (row E o) (query E c (i+1))) :
    ∃ C L, body E o = forest (C :: L) ∧ Pays (priceRow (x+1) C) x (query E c (i+1)) ∧
      Noninc (tokens (priceRow (x+1) C)) := by
  have h := std_inL std
  have start : cutStart E c (i+1) = p := by simp [cutStart,a]
  let v : ColAddr := ⟨o.path,o.col+1⟩
  have no := no_owner h (mem_colAddrs_of_parents a) (List.getElem?_eq_some_iff.mp a).1
    (query_pos a) (start.symm ▸ path) r eq
  obtain ⟨d,vis⟩ := next_visible r no
  obtain ⟨L,u⟩ := body_first rfl (nearest_direct h a path d vis) (ColAddr.resolve_num r)
  refine ⟨_,_,u,?_⟩
  rw [← d]
  exact ⟨first_budget std a path d vis,native_order std v⟩

theorem due_strict (hi : i < R.length) (hj : j < R.length) (eq : due R i = due R j) : i = j := by
  rw [← keys_length] at hi hj
  rcases lt_trichotomy i j with l|l|l
  · exact absurd eq (cutQuery_strictMono (Nat.succ_lt_succ l) hj).ne
  · exact l
  exact absurd eq (cutQuery_strictMono (Nat.succ_lt_succ l) hi).ne'

theorem due_tail (hi : i < R.length) : rest R (due R i) = R.drop (i+1) := by
  have t : pos R (due R i) = i+1 := by
    apply cursor_unique (cutQuery_noninc _ _) (by rw [keys_length];exact hi) le_rfl
    exact fun h => cutQuery_lt_succ _ h
  rw [rest,t]

end R5Z.Phys
