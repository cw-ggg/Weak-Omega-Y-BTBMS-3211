import R5ZBTFirstAlong
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

theorem level (r : ℕ) (l : InLevel c k p) : InLevel (loc r c) k (p+r) := by
  rintro rfl π i j e
  let o : ColAddr := ⟨π,i⟩
  have f : o.container (loc r c) = some ⟨o,j⟩ :=
    (ColAddr.container_spec _ _ _).mpr ⟨rfl,⟨[],by rw [List.append_nil];exact e.symm⟩⟩
  let A : Forest := .node (List.replicate r [])
  have eq : R5ZBTAdmit.spot A = loc r := by simp [R5ZBTAdmit.spot,A,Tree.cols,loc]
  rw [← eq] at f
  obtain ⟨b,g,h⟩ := R5ZBTAdmit.host_inside f
  obtain ⟨w,t⟩ := ((ColAddr.container_spec _ _ _).mp h).2
  have len (a : ColAddr) : (loc r a).path.length = a.path.length := by rw [loc,underCol];split <;> (rename_i u;rw [u] <;> rfl)
  have e' : c.path.length = o.path.length + 1 := by rw [← len c,e,List.length_append];rfl
  rw [eq] at g
  have e'' : o.path.length = b.path.length := by rw [g,len]
  have y : c.path.length = b.path.length + 1 + w.length := by rw [← t,EntryAddr.heightPath];simp;omega
  obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [List.append_nil] at t
  change o.num 0 ≤ _;rw [g,loc_num];exact Nat.add_le_add_right (l rfl _ _ _ t.symm) _

theorem Slice.up (s : Slice E T r) (u : IsUpward (sub r T) c k p) (v : 0 < c.num 0) :
    IsUpward E (loc r c) k (p+r) := by
  rw [isUpward_iff_parents_D7,sub_mem,sub_parents,List.length_map,List.getElem?_map] at u
  rw [isUpward_iff_parents_D7,Tree.mem_colAddrs_iff,parents,s.col u.1 v,← parents]
  refine ⟨(Tree.mem_colAddrs_iff _ _).mp u.1,u.2.1,?_⟩
  intro q e;have := u.2.2 (q-r) (by rw [e];rfl);omega

theorem Slice.fix_suffix (s : Slice E T r) (m : c ∈ T.colAddrs) (v : 0 < c.num 0) (k : ℕ) :
    suffix E (loc r c) k = suffix T c k := by
  have e := Tree.node.inj (s.after_eq m)
  rw [suffix,suffix,R5Z.Phys.raw,R5Z.Phys.raw,s.col m v,e]

theorem pull_shift (a : Last r F) (b : Last r G) (e : F ≤ shift (p+r) n G) :
    sub r F ≤ shift p n (sub r G) := by
  rw [← a.remove,remove_le]
  apply le_trans e
  apply le_trans (shift_le_shift_D3 _ _ b.le)
  refine le_of_eq ?_
  unfold back shift
  conv_lhs => rw [treeMap_map]
  conv_rhs => rw [treeMap_map]
  congr 1;funext i;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega

theorem Slice.inner (s : Slice E T r) (st : IsStd E) (v : 0 < p) (a0 : Ready r T c k)
    (u : IsUpward (sub r T) c k p) (l : InLevel c k p) (path : Along (sub r T) c k p)
    (b : c.resolve 0 p = some o) :
    suffix (sub r T) c k ≤ shift p (c.num 0-p) (suffix (sub r T) o (idx (sub r T) c o k)) := by
  have g := up_path s a0 path
  have e := native_cut st (s.up u a0.2.1) (level r l) g (lifted_res r b)
  have m := mem_colAddrs_of_onStack a0.1 ((ColAddr.resolve_spec _ _ _ _).mp b).1
  rw [← idx,(source s a0 v b g).1,s.fix_suffix a0.1 a0.2.1,s.fix_suffix m (by rwa [ColAddr.resolve_num b]),
    loc_num,Nat.add_sub_add_right] at e
  rw [sub_suffix,sub_suffix]
  exact pull_shift (s.last.suffix a0.1 _) (s.last.suffix m _) e.le
end R5ZBTFirst
