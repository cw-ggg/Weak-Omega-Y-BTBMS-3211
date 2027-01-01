import R5ZPhysBypass

/-! 从空查询的上升点推出原生同胞的整列实付序。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT
variable {E : Forest} {c o : ColAddr} {x i p q : ℕ}

theorem base_interval (h : InL E) (b : Base E c x p) (lo : p ≤ i) (hi : i ≤ x) :
    Base E c i p := by
  induction x, hi using Nat.le_induction with
  | base => exact b
  | succ x hi ih =>
    obtain ⟨u,e,t⟩ := b.cases_head.resolve_left (by omega)
    have a := spx_edge_nil h.1 h.2.2.2.1 e
    rw [Nat.add_sub_cancel] at a
    exact ih (a.trans t)

theorem first_level (h : CondI E) (a : (parents E c)[0]? = some q) (l : q ≤ p) :
    InLevel c 0 p := by
  intro _ π j k z
  let e : EntryAddr := ⟨⟨π,j⟩,k⟩
  have loc : c = ⟨e.heightPath,c.col⟩ := by rw [show e.heightPath = c.path from z.symm]
  obtain ⟨C,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents a))
  obtain ⟨m,b,D,rfl,d⟩ := condI_col_D7 h (e := e) (j := c.col) (col := C) (by rw [← loc];exact g)
  rw [parents,g,Option.getD_some,List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at a
  exact d.trans (a.le.trans l)

theorem upper_child (std : IsStd E) (a : (parents E c)[0]? = some q)
    (l : q < p) (path : Base E c (c.num 0-1) p) (r : c.resolve 0 p = some o) :
    tokens (row E c) ≤ tokens (row E o) := by
  have up : IsUpward E c 0 p := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents a,Nat.zero_le _,fun _ z => (Option.some.inj (z.symm.trans a)).trans_lt l⟩
  have z : Along E c 0 p := by simpa [Along,cutStart,cutQuery_zero] using path
  have y := (strict_exit std up (first_level (std_inL std).2.1 a l.le) z r).weak
  simpa [query,cutQuery_zero,rest,pos,cursor_nil_right] using y

/-- 同一实父的任意较早直接孩子都能压住新列。空查询路径可以越过多个兄弟。 -/
theorem native_sibling (std : IsStd E) (a : (parents E c)[0]? = some q)
    (r : c.resolve 0 i = some o) (b : (parents E o)[0]? = some q) :
    tokens (row E c) ≤ tokens (row E o) := by
  have h := std_inL std
  have li : q < i := (parent_lt h.1 b).trans_eq (ColAddr.resolve_num r)
  induction N : c.num 0 using Nat.strongRecOn generalizing c with
  | ind n ih =>
    have t := previous_paid h a
    have hi := ColAddr.resolve_lt r
    obtain ⟨p,path,e⟩ := t.cases_tail.resolve_left (by omega)
    have l := edge_lt h.1 e
    obtain ⟨u,ru,eu⟩ := e
    rw [Scan.resp_eq_parents,cursor_nil_right] at eu
    have ge : i ≤ p := by
      by_contra! bad
      obtain ⟨j,⟨d,rd,v⟩,t'⟩ := (base_interval h path bad.le (by omega : i ≤ c.num 0 - 1)).cases_head.resolve_left bad.ne'
      obtain rfl := Option.some.inj (r.symm.trans rd)
      rw [Scan.resp_eq_parents,cursor_nil_right] at v
      have y := Option.some.inj (v.symm.trans b)
      have k := path_le h.1 t'
      omega
    have less := upper_child std a l path ru
    rcases ge.eq_or_lt with rfl|lt
    · obtain rfl := Option.some.inj (r.symm.trans ru);exact less
    have small := (ColAddr.resolve_lt ru).trans_eq N
    have visible : u.resolve 0 i = some o := (ColAddr.resolve_of_resolve_lt ru lt).trans r
    exact less.trans (ih _ small eu visible (ColAddr.resolve_num ru))

end R5Z.Phys
