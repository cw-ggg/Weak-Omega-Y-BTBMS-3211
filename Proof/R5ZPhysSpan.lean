import R5ZPhysEqual

/-! 底父的先序区间、含等支付与严格宿主。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT Relation
variable {E : Forest} {c o : ColAddr} {k p x y : ℕ} {W : List Key}

abbrev Base (E : Forest) (c : ColAddr) := Path E (actualKeys E) c []

theorem first_to_paid (h : InL E) (payed : (parents E c)[k]? = some p) :
    ∃ q, (parents E c)[0]? = some q ∧ Base E c q p := by
  induction k generalizing p with
  | zero => exact ⟨p,payed,.refl⟩
  | succ k ih =>
    have lt := (List.getElem?_eq_some_iff.mp payed).1
    have prev := List.getElem?_eq_getElem (l := parents E c) (i := k) (by omega)
    obtain ⟨q,hq,s⟩ := ih prev
    have t := h.2.2.2.1 c (mem_colAddrs_of_parents payed) _ _ payed
    simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,prev,Option.getD_some] at t
    exact ⟨q,hq,s.trans (spx_path_nil h.1 h.2.2.2.1 (cutQuery_noninc _ _) t)⟩

theorem previous_paid (h : InL E) (payed : (parents E c)[k]? = some p) :
    Base E c (c.num 0-1) p := by
  obtain ⟨q,hq,s⟩ := first_to_paid h payed
  have t := h.2.2.2.1 c (mem_colAddrs_of_parents hq) _ _ hq
  simp only [if_true,cutQuery_zero] at t
  exact t.trans s

theorem g_base (h : InL E) (r : c.resolve 0 x = some o)
    (payed : (parents E o)[k]? = some p) : Base E c x p := by
  obtain ⟨q,hq,s⟩ := first_to_paid h payed
  have l := parent_lt h.1 hq
  rw [ColAddr.resolve_num r] at l
  refine .head ⟨o,r,?_⟩ ((path_congr_stack h.1
    (fun _ i => ColAddr.resolve_of_resolve_lt r i) l).mp s)
  rw [Scan.resp_eq_parents,cursor_nil_right];exact hq

theorem f_base (h : InL E) (t : FPath E c W x p) : Base E c x p := by
  induction t with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨o,r,s⟩ := edge
    rw [read_f,read_g] at s
    split at s <;> exact ih.trans (g_base h r s)

/-- 非空付款路径上的所有间隔号均仍在此底根的先序区间中。 -/
theorem span (h : InL E) (ne : 0 < k) (len : k ≤ (parents E c).length)
    (path : FPath E c W (cutStart E c k) p) (lt : p < x) (r : c.resolve 0 x = some o) :
    ∃ q, (parents E o)[0]? = some q ∧ p ≤ q := by
  have last := List.getElem?_eq_getElem (l := parents E c) (i := k-1) (by omega)
  have base := previous_paid h last
  have b := f_base h path
  rw [cutStart,if_neg ne.ne',last,Option.getD_some] at b
  have n := base.trans b
  have z := ColAddr.resolve_lt r
  have down : ∀ m i : ℕ, i + m = c.num 0 - 1 → p ≤ i → Base E c i p := by
    intro m
    induction m with
    | zero => intro i e _;rw [show i = c.num 0 - 1 by omega];exact n
    | succ m ih =>
      intro i e le
      obtain ⟨y,s,t⟩ := (ih (i+1) (by omega) (by omega)).cases_head.resolve_left (by omega)
      have u := spx_edge_nil h.1 h.2.2.2.1 s
      rw [Nat.add_sub_cancel] at u
      exact u.trans t
  obtain ⟨q,⟨u,ru,t⟩,s⟩ := (down (c.num 0-1-x) x (by omega) lt.le).cases_head.resolve_left lt.ne'
  obtain rfl := Option.some.inj (r.symm.trans ru)
  rw [Scan.resp_eq_parents,cursor_nil_right] at t
  exact ⟨q,t,path_le h.1 s⟩

theorem pos_native (E : Forest) (o : ColAddr) (W : List Key) :
    pos (row E o) W = cursor (actualKeys E o) (W.map (↑)) := (scan_eq E o W).symm

theorem f_witness (ne : W ≠ []) (d : Noninc W) (fpay : f (row E o) W = some p) :
    ∃ j : ℕ, (parents E o)[j]? = some p ∧ W.map (↑) ≤ boundary (actualKeys E o) j := by
  rw [read_f,read_g] at fpay
  split at fpay
  · rename_i he
    have nz := (hit_start ne he).1
    refine ⟨_,fpay,?_⟩
    rw [boundary_eq_cutQuery,Nat.sub_add_cancel nz,query_eq]
    exact (congrArg (fun l : List Key => l.map (fun x : Key => (x : WithTop Key))) (show query E o _ = W from he)).symm.le
  · refine ⟨_,fpay,?_⟩
    have q : Noninc (W.map (fun x : Key => (x : WithTop Key))) := List.Pairwise.map _
      (fun _ _ h => WithTop.coe_strictMono.monotone h) d
    rw [pos_native] at fpay ⊢
    rw [boundary_eq_cutQuery]
    apply le_of_lt
    apply (cursor_spec _ _ q).2
    rw [← length_parents_F7]
    exact (List.getElem?_eq_some_iff.mp fpay).1

/-- 即使以含等路径走到宿主，也不能用尽包住当事列的那件内价。 -/
theorem f_owner (h : InL E) (hc : c ∈ E.colAddrs) (len : k ≤ (parents E c).length)
    (ne : query E c k ≠ []) (path : FPath E c (query E c k) (cutStart E c k) p)
    (r : c.resolve 0 p = some o) {e : EntryAddr} (ce : o.container c = some e) :
    pos (row E o) (query E c k) ≤ e.idx := by
  rw [pos_native,← query_eq]
  apply cursor_le_of_lt_cutQuery (cutQuery_noninc _ _) (container_idx_lt_F7 hc ce)
  rcases path.cases_tail with eq|⟨x,_,t⟩
  · exact cut_barrier_read h hc len (eq ▸ .refl) r ce
  have lt := FEdge.lt h.1 t
  obtain ⟨u,ru,fu⟩ := t
  obtain ⟨j,pay,bnd⟩ := f_witness ne (cutQuery_noninc _ _) fu
  have rn := ColAddr.resolve_num r
  obtain ⟨eo,con⟩ := (ColAddr.container_spec _ _ _).mp ce
  rw [← query_eq] at bnd
  have sub : e.Contains u := EntryAddr.contains_of_resolve con ru (by rwa [eo,rn])
  have ret := (barrier_joint h.1 h.2.2.2.1 h.2.2.2.2 (mem_entryAddrs_of_contains hc con)
    (mem_colAddrs_of_parents pay) sub (List.getElem?_eq_some_iff.mp pay).1.le).2
  rw [ReturnBound,eo,rn,boundary_eq_cutQuery (actualKeys E o)] at ret
  exact bnd.trans_lt (ret pay)

end R5Z.Phys
