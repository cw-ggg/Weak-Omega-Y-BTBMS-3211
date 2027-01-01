import R5ZBTAdmitStrict
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

theorem root_predict (l : InL E) (u : IsUpward E c k 0) (v : InL (litCap E c k 0))
    (e : (safePrefix E (bound E c)).cols.head? = some [])
    (z : after E c < shift 0 (c.num 0) (.node (safePrefix E (bound E c)).cols.tail)) :
    Success (litCap E c k 0) (localSuffix E c) := by
  have s := stopData_litCap u
  obtain ⟨rd,w⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary (litCap_ordinary l.2.1 u v.1 v.2.1))
  refine ⟨_,_,s,w,ker_kernelDefined v s w,?_⟩
  obtain ⟨r,_,idx,_,_,_⟩ := rootData_spec s w
  have cr : rd.col = outer 0 := Option.some.inj (r.symm.trans (root_resolve (lt_num_of_litCap_D7 u v.1)))
  obtain ⟨m,b,t⟩ := isUpward_iff_parents_D7.mp u
  have eq : k = (parents E c).length := b.eq_or_lt.resolve_right fun f =>
    Nat.not_lt_zero _ (t _ (List.getElem?_eq_getElem f))
  rw [parents,List.length_map] at eq
  let U := safePrefix E (bound E c)
  have h : U.colAt (outer 0) = some [] := by
    rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,← List.head?_eq_getElem?];exact e
  have f : rootTail U rd rd.cursor = .node ([] :: U.cols.tail) := by
    rw [rootTail,idx,cr,h,Option.getD_some,List.drop_nil,← List.drop_one];rfl
  rw [filling_identity v.1 s w,context_litCap_localSuffix u s,f]
  change localSuffix E c < diamond (((E.colAt c).getD []).take k) (shift 0 (c.num 0-0) (.node ([] :: U.cols.tail)))
  rw [eq,List.take_length,Nat.sub_zero,ker_shift_node,List.map_cons,diamond,Tree.mapCol,List.append_nil,
    suffix_split m,board_lt,board,board,List.map_cons,List.map_cons]
  rw [after,ker_shift_node,board_lt] at z
  exact List.Lex.cons z

theorem cap_path (l : InL E) (u : IsUpward E c k p) (v : InL (litCap E c k p)) : Along E c k p := by
  obtain ⟨hc,hk,_⟩ := isUpward_iff_parents_D7.mp u
  have a := capping_forward v.1 v.2.2.2.1 v.2.2.2.2 (sel:=routeCols _) (fun _ h => h)
  have m := (Tree.mem_colAddrs_iff _ c).mpr (by rw [(litCap_colAt_self u).1];rfl)
  have t := (aAt_litCap_final_D7 u).mp ((condAK_iff _ _).mp a _ m k)
  exact actual_path_of_active_G3 hc
    (fun _ he con => cut_barrier l.1 l.2.2.2.1 l.2.2.2.2 he hc con hk) t

theorem local_cap (s : Strong x.val.val) (t : Supplied d) (r : best d < adjoin x.val.val d)
    (u : IsUpward (adjoin x.val.val d) (spot x.val.val a) k p)
    (v : InL (litCap (adjoin x.val.val d) (spot x.val.val a) k p))
    (z : a.num 0 = 0 → k ≠ 0) :
    Success (litCap (adjoin x.val.val d) (spot x.val.val a) k p) (tail x.val.val d a) := by
  have l := valid s t
  have path := cap_path l u v
  obtain ⟨q,rfl,_⟩ := lower_along (positive s) l.1 z path
  cases q with
  | zero =>
    have b := paid_bound s t u path r
    exact root_predict l u v b.1 b.2
  | succ i => exact cap_inner s t u z v path
end R5ZBTAdmit
