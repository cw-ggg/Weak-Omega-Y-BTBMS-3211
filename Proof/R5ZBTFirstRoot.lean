import R5ZBTFirstOrder
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! 入口双裸读尽时用正父比较，未尽时由真实归零路径使用最大材料。 -/

def Paid (E T : Forest) (r : ℕ) := ∀ {c : ColAddr} {k : ℕ}, IsUpward E (loc r c) k 0 →
  Along E (loc r c) k 0 → mat E (loc r c) ≤ sub r T

theorem at_end (u : IsUpward (sub r T) c k 0) : k = (R5Z.Phys.raw T c).length := by
  obtain ⟨_,l,t⟩ := isUpward_iff_parents_D7.mp u
  have e := l.eq_or_lt.resolve_right (fun b => Nat.not_lt_zero _ (t _ (List.getElem?_eq_getElem b)))
  rw [sub_parents,List.length_map,parents,List.length_map] at e;exact e

theorem end_suffix (h : k = (R5Z.Phys.raw T c).length) : suffix T c k = rooted (after T c) := by
  rw [suffix,h,List.drop_length];rfl

theorem first_suffix (h : T.cols.head? = some []) (i : ℕ) : suffix T (outer 0) i = T := by
  rw [suffix,R5Z.Phys.raw,outer,Tree.colAt,Tree.forestAt,Option.bind_some,← List.head?_eq_getElem?,h,
    Option.getD_some,List.drop_nil,follow,Tree.forestAt,Option.getD_some,List.drop_one]
  exact root_tail h

theorem sub_root (r : ℕ) (G : Forest) : sub r (rooted G) = rooted (sub r G) := by
  rw [sub,rooted,Tree.map,Tree.mapCols,rooted,sub,ker_map_cols,treeMapCols_eq_map];rfl

theorem shift_root (r : ℕ) (G : Forest) : shift 0 r (rooted G) = rooted (shift 0 r G) := by
  rw [shift,rooted,Tree.map,Tree.mapCols,rooted,shift,ker_map_cols,treeMapCols_eq_map];rfl

theorem Slice.root (s : Slice E T r) (st : IsStd E) (paid : Paid E T r) (a0 : Ready r T c k)
    (u : IsUpward (sub r T) c k 0) (l : InLevel c k 0) (path : Along (sub r T) c k 0) :
    suffix (sub r T) c k ≤ shift 0 (c.num 0-0) (suffix (sub r T) (outer 0) (idx (sub r T) c (outer 0) k)) := by
  have route := up_path s a0 path
  have up := s.up u a0.2.1
  have res := lifted_res r (root_resolve a0.2.1)
  have e := native_cut st up (level r l) route res
  have start := s.start
  have first : loc r (outer 0) = outer r := by simp [loc,underCol]
  rw [first,Nat.zero_add] at res
  rw [Nat.zero_add] at route up
  rw [s.fix_suffix a0.1 a0.2.1,loc_num,Nat.add_sub_add_right,first,Nat.zero_add,← idx] at e
  rw [sub_suffix,sub_suffix,first_suffix s.top]
  let j := idx E (loc r c) (outer r) k
  by_cases h : 2 ≤ j
  · have t : suffix E (outer r) j = T := by
      rw [suffix,R5Z.Phys.raw,start,Option.getD_some,List.drop_eq_nil_of_le (show doubleRoot.length ≤ j from h)]
      change rooted (after E (outer r)) = T
      rw [s.tail,root_tail s.top]
    rw [t] at e;apply pull_shift (s.last.suffix a0.1 _) s.last;rw [Nat.zero_add];exact e.le
  have y : g (row E (outer r)) (query E (loc r c) k) = some 0 := by
    rw [read_g,← idx,parents,start]
    have y : j = 0 ∨ j = 1 := by omega
    change ([0,0] : List ℕ)[j]? = some 0
    rcases y with y|y <;> rw [y] <;> rfl
  have p0 : Along E (loc r c) k 0 := of_along rfl ((to_along route rfl).tail
    ((read_edge _ _ _ _ _).mpr ⟨_,res,y⟩))
  have len : (parents E (loc r c)).length = k := by
    rw [parents,s.col a0.1 a0.2.1,List.length_map,at_end u];rfl
  have up0 : IsUpward E (loc r c) k 0 := isUpward_iff_parents_D7.mpr
    ⟨(position s a0).1,len.ge,by intro p m;rw [List.getElem?_eq_none len.le] at m;contradiction⟩
  have b := paid up0 p0
  let D := Tree.node T.cols.tail
  have eq : sub r T = rooted (sub r D) := by rw [← sub_root,show rooted D = T from root_tail s.top]
  rw [mat,loc_num,s.after_eq a0.1,eq,material,rooted_le,remove_le] at b
  rw [end_suffix (at_end u),sub_root,eq,Nat.sub_zero,shift_root,rooted_le,← Last.remove (F:=after T c) (s.last.atCol a0.1).right,remove_le]
  apply le_trans b;exact le_of_eq (by
    rw [shift,shift,shift];conv_rhs => rw [treeMap_map]
    congr 1;funext i;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega)

theorem Slice.ordered (s : Slice E T r) (st : IsStd E) (paid : Paid E T r) : Ordered (sub r T) := by
  intro c o k p u l path b
  obtain ⟨m,k0,_⟩ := isUpward_iff_parents_D7.mp u
  rw [sub_mem] at m
  rw [sub_parents,List.length_map] at k0
  have v := (Nat.zero_le p).trans_lt (ColAddr.resolve_lt b)
  by_cases h : k < (parents T c).length ∨ follow T c ≠ []
  · have a0 := ready s.last m v k0 h
    rcases Nat.eq_zero_or_pos p with rfl|p0
    · obtain rfl := Option.some.inj (b.symm.trans (root_resolve v))
      exact s.root st paid a0 u l path
    exact s.inner st p0 a0 u l path b
  push Not at h
  have len := k0.antisymm h.1
  rw [parents,List.length_map] at len
  rw [sub_suffix,end_suffix len,after,h.2]
  change rootBT ≤ _
  rw [rootBT,suffix,ker_shift_node,List.map_cons,board_le]
  exact cons_more (le_of_not_gt (List.not_lt_nil _))

theorem Slice.native (s : Slice E T r) (st : IsStd E) (paid : Paid E T r) (h : sub r T ≤ y.val.val) :
    Native (sub r T) := native_of_order s.inL (s.ordered st paid) h
end R5ZBTFirst
