import R5ZPhysAmount
import R5ZPhysBTRequired

/-! 由原生准入性逐次把金额上界传回实际底父链的第一直接孩子。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {c o : ColAddr} {i j k p q m : ℕ} {V W : List Key} {S : Stack}

theorem ancestor_paid (h : InL E) (s : (parents E c)[0]? = some q)
    (a : (parents E c)[i]? = some p) : Base E c q p := by
  obtain ⟨r,u,v⟩ := first_to_paid h a
  obtain rfl := Option.some.inj (s.symm.trans u);exact v

theorem ascend (std : IsStd E) (first : (parents E c)[0]? = some q)
    (a : (parents E c)[i]? = some m) (b : (parents E c)[i+1]? = some p) (lt : p < m)
    (n : Noninc V) (l : i+1 ≤ k) (e : bill p V = ((row E c).drop (i+1)).take (k+1-(i+1)))
    (nv : V ≠ []) : ∃ y u j, c.resolve 0 y = some u ∧ Base E c q y ∧
      (parents E u)[j]? = some p ∧ query E c (k+1) ≤ query E u (j+1) := by
  have h := std_inL std
  have t := h.2.2.2.1 c (mem_colAddrs_of_parents first) _ _ b
  have start : cutStart E c (i+1) = m := by simp [cutStart,a]
  change Along E c (i+1) p at t
  unfold Along at t
  rw [start] at t
  obtain ⟨y,path,edge⟩ := t.cases_tail.resolve_left lt.ne
  have hi := edge_lt h.1 edge
  have base := (ancestor_paid h first a).trans (spx_path_nil h.1 h.2.2.2.1 (cutQuery_noninc _ _) path)
  rw [query_eq] at edge
  obtain ⟨u,r,send⟩ := (read_edge _ _ _ _ _).mp edge
  have up : IsUpward E c (i+1) y := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents b,(List.getElem?_eq_some_iff.mp b).1.le,
     fun z v => (Option.some.inj (v.symm.trans b)).trans_lt hi⟩
  have past : Along E c (i+1) y := by unfold Along;rw [start];exact path
  have x := (strict_exit std up (fun w => (Nat.succ_ne_zero _ w).elim) past r).weak
  have paid : tokens (bill p V) ≤ tokens ((row E c).drop (i+1)) := by
    rw [e,tokens,tokens,List.map_take]
    exact (OY.pre_le _ (List.drop _ _)).trans_eq (List.take_append_drop _ _)
  obtain ⟨j,z,l'⟩ := sender_reprice (paid.trans x) (cutQuery_noninc _ _) send (native_order std u) nv
  rw [parent_row] at z
  exact ⟨y,u,j,r,base,z,(same_band n l e).trans_le l'⟩

/-- 本列或者直接为实付父的孩子，或者实际前栈中有唯一底祖先方向的高孩子。 -/
theorem direct_amount (std : IsStd E) (first : (parents E c)[0]? = some q)
    (pay : (parents E c)[k]? = some p) : q = p ∨
    ∃ x o j, c.resolve 0 x = some o ∧ Base E c q x ∧ (parents E o)[0]? = some p ∧
      (parents E o)[j]? = some p ∧ query E c (k+1) ≤ query E o (j+1) := by
  have h := std_inL std
  induction N : c.num 0 using Nat.strongRecOn generalizing c q k with
  | ind n ih =>
    obtain ⟨j,V,l,a,e,v,d,z⟩ := first_slot h pay
    rcases z with rfl|⟨i,m,rfl,b,lt⟩
    · exact .inl (Option.some.inj (first.symm.trans a))
    have nv : V ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨y,u,k',r,path,yPay,le⟩ := ascend std first b a lt d l e nv
    obtain ⟨q',fu,_⟩ := first_to_paid h yPay
    have sy := (ColAddr.resolve_lt r).trans_eq N
    have num := ColAddr.resolve_num r
    rcases ih y sy fu yPay num with rfl|⟨x,o,j,ro,back,z,paid,lo⟩
    · exact .inr ⟨y,u,k',r,path,fu,yPay,le⟩
    have lx := (ColAddr.resolve_lt ro).trans_eq num
    have vis := (ColAddr.resolve_of_resolve_lt r lx).symm.trans ro
    have climb := path.trans (g_base h r fu)
    have step := (path_congr_stack h.1 (fun _ i => ColAddr.resolve_of_resolve_lt r i)
      ((parent_lt h.1 fu).trans_eq num)).mp back
    exact .inr ⟨x,o,j,vis,climb.trans step,z,paid,le.trans lo⟩

theorem direct_over (std : IsStd E) (first : (parents E c)[0]? = some p)
    (pay : (parents E c)[k]? = some p) (hi : W < query E c (k+1)) : Over (row E c) p W := by
  refine ⟨k,?_,hi⟩
  intro j l
  have h := std_inL std
  have z := List.getElem?_eq_getElem (l := parents E c) (l.trans_lt (List.getElem?_eq_some_iff.mp pay).1)
  rw [parent_row,z,Option.some.injEq]
  exact le_antisymm (parent_order h first z (Nat.zero_le _)) (parent_order h z pay l)

theorem base_through (s : StackAt E c S) (v : CondV E) (path : Base E c q m)
    (a : Through S p W m) : Through S p W q := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact a
  | head e _ ih =>
    have lt := edge_lt v e
    obtain ⟨o,r,paid⟩ := e
    rw [Scan.resp_eq_parents,cursor_nil_right] at paid
    exact .next lt (by rw [s.earlier r,parent_row];exact paid) ih

theorem paid_through (std : IsStd E) (s : StackAt E c S) (first : (parents E c)[0]? = some q)
    (pay : (parents E c)[k]? = some p) (hi : W < query E c (k+1)) :
    q = p ∨ Through S p W q := by
  rcases direct_amount std first pay with z | ⟨x,o,j,r,path,f,a,l⟩
  · exact .inl z
  right
  have v := (std_inL std).1
  refine base_through s v path (.first ((parent_lt v f).trans_eq (ColAddr.resolve_num r)) ?_)
  rw [s.earlier r]
  exact direct_over std f a (hi.trans_le l)

theorem through_grow {A : Stack} (sub : A <+: S) (l : q < A.length)
    (a : Through A p W q) : Through S p W q := by
  obtain ⟨D,rfl⟩ := sub
  induction a with
  | first e v =>
    exact .first e (by rw [PhysBT.read,List.getElem?_append_left l];exact v)
  | next k v _ ih =>
    exact .next k (by rw [PhysBT.read,List.getElem?_append_left l];exact v) (ih (k.trans l))

theorem step_through (std : IsStd E) (s : StackAt E c S) (r : c.resolve 0 m = some o)
    (pay : (parents E o)[k]? = some p) (hi : W < query E o (k+1)) : Through S p W m := by
  obtain ⟨x,first,_⟩ := first_to_paid (std_inL std) pay
  have t := s.prefix r
  have l := parent_lt (std_inL std).1 first
  have k := l.trans_eq (ColAddr.resolve_num r)
  rcases paid_through std t first pay hi with rfl|v
  · refine .first k ?_
    rw [s.earlier r]
    exact direct_over std first pay hi
  exact .next k (by rw [s.earlier r,parent_row];exact first)
    (through_grow (List.take_prefix _ _) (l.trans_eq t.len.symm) v)

/-- 严格实付路径有一步时，必经严格高于该额的第一直接孩子。 -/
theorem strict_through (std : IsStd E) (s : StackAt E c S) (n : Noninc W)
    (path : GPath E c W q p) (lt : p < q) : Through S p W q := by
  have h := std_inL std
  obtain ⟨m,t,e⟩ := path.cases_tail.resolve_left lt.ne
  have b := spx_path_nil h.1 h.2.2.2.1
    (List.Pairwise.map _ (fun _ _ e => WithTop.coe_strictMono.monotone e) n) t
  apply base_through s h.1 b
  obtain ⟨o,r,z⟩ := (read_edge _ _ _ _ _).mp e
  rw [read_g] at z
  apply step_through std s r z
  apply (cursor_spec (keys (row E o)) _ n).2
  simp only [row,keys,priceRow,raw,List.length_map]
  simpa only [parents,List.length_map,row,raw,pos,keys,priceRow] using (List.getElem?_eq_some_iff.mp z).1

end R5Z.Phys
