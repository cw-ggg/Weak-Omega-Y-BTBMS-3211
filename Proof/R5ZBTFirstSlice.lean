import R5ZBTFirstKey
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! T 暂留原父号，只把入口双裸改为空根。其余地址保留相对栈位。 -/
abbrev loc (r : ℕ) := underCol (outer r)
structure Slice (E T : Forest) (r : ℕ) : Prop where
  top : T.cols.head? = some []
  start : E.colAt (outer r) = some doubleRoot
  tail : after E (outer r) = .node T.cols.tail
  last : Last r T
  legal : InL E

theorem loc_num (r : ℕ) (c : ColAddr) : (loc r c).num 0 = c.num 0 + r := by rw [loc,num,outer_num]

theorem lifted_res (r : ℕ) (e : c.resolve 0 p = some o) : (loc r c).resolve 0 (p+r) = some (loc r o) := by
  have h := resolve (outer r) e;rw [outer_num] at h;exact h

theorem Slice.drop (s : Slice E T r) : E.cols.drop (r+1) = T.cols.tail := Tree.node.inj s.tail

theorem Slice.cols (s : Slice E T r) {i : ℕ} (l : 0 < i) : E.cols[r+i]? = T.cols[i]? := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [← List.getElem?_tail,← s.drop,List.getElem?_drop];congr 1;omega

theorem Slice.deep (s : Slice E T r) {π : List (ℕ × ℕ)} (m : (⟨(i,j)::π,k⟩ : ColAddr) ∈ T.colAddrs) :
    E.forestAt ((r+i,j)::π) = T.forestAt ((i,j)::π) := by
  have l : 0 < i := by
    by_contra! e;obtain rfl := Nat.eq_zero_of_le_zero e
    rw [Tree.mem_colAddrs_iff,Tree.colAt_cons,← List.head?_eq_getElem?,s.top] at m
    simp at m
  rw [ker_forestAt_cons,ker_forestAt_cons,s.cols l]

theorem Slice.col (s : Slice E T r) (m : c ∈ T.colAddrs) (v : 0 < c.num 0) : E.colAt (loc r c) = T.colAt c := by
  obtain ⟨π,k⟩ := c
  cases π with
  | nil => exact s.cols (by simpa [ColAddr.num] using v)
  | cons x π =>
    obtain ⟨i,j⟩ := x
    change (E.forestAt ((r+i,j)::π)).bind (fun f => f.cols[k]?) = _
    rw [s.deep m];rfl

theorem Slice.after_eq (s : Slice E T r) (m : c ∈ T.colAddrs) : after E (loc r c) = after T c := by
  obtain ⟨π,k⟩ := c
  cases π with
  | nil =>
    change Tree.node (E.cols.drop (r+k+1)) = Tree.node (T.cols.drop (k+1))
    rw [show r+k+1 = r+1+k by omega,← List.drop_drop,s.drop,← List.drop_one,List.drop_drop,Nat.add_comm 1]
  | cons x π =>
    obtain ⟨i,j⟩ := x
    change Tree.node (((E.forestAt ((r+i,j)::π)).getD Tree.empty).cols.drop (k+1)) = _
    rw [s.deep m];rfl

theorem sub_col (r : ℕ) (T : Forest) (c : ColAddr) : (sub r T).colAt c = (T.colAt c).map (Tree.mapCol (·-r)) := by
  rw [sub,Tree.colAt,Tree.colAt,ker_forestAt_map];cases T.forestAt c.path <;> simp [ker_map_cols]

theorem sub_mem (r : ℕ) (T : Forest) (c : ColAddr) : c ∈ (sub r T).colAddrs ↔ c ∈ T.colAddrs := by
  rw [Tree.mem_colAddrs_iff,sub_col,Option.isSome_map,Tree.mem_colAddrs_iff]

theorem sub_raw (r : ℕ) (T : Forest) (c : ColAddr) : R5Z.Phys.raw (sub r T) c = Tree.mapCol (·-r) (R5Z.Phys.raw T c) := by
  rw [R5Z.Phys.raw,R5Z.Phys.raw,sub_col];cases T.colAt c <;> rfl

theorem sub_parents (r : ℕ) (T : Forest) (c : ColAddr) : parents (sub r T) c = (parents T c).map (·-r) := by
  rw [parents,← R5Z.Phys.raw,sub_raw,treeMapCol_eq_map,List.map_map,parents,List.map_map];rfl

theorem sub_suffix (r : ℕ) (T : Forest) (c : ColAddr) (k : ℕ) : suffix (sub r T) c k = sub r (suffix T c k) := by
  simp only [suffix,sub_raw,follow,sub,ker_forestAt_map,Tree.map,Tree.mapCols,treeMapCol_eq_map,List.map_drop]
  cases T.forestAt c.path <;> simp [Tree.empty,ker_map_cols,treeMapCols_eq_map]
  rfl

theorem sub_entry (h : (sub r T).entryAt ⟨c,i⟩ = some (p,F)) :
    ∃ q G, T.entryAt ⟨c,i⟩ = some (q,G) ∧ p = q-r ∧ F = sub r G := by
  rw [Tree.entryAt,sub_col] at h
  cases e : T.colAt c with
  | none => simp [e] at h
  | some a =>
    rw [e,Option.map_some,Option.bind_some,treeMapCol_eq_map,List.getElem?_map] at h
    obtain ⟨⟨q,G⟩,z,u⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,_,by rw [Tree.entryAt,e];exact z,(Prod.mk.inj u).1.symm,(Prod.mk.inj u).2.symm⟩

theorem Slice.pos (s : Slice E T r) (m : R5Z.Phys.raw T c ≠ []) : 0 < c.num 0 := by
  by_contra! v;rw [R5ZBTAdmit.zero_addr (Nat.eq_zero_of_le_zero v),R5Z.Phys.raw,outer,Tree.colAt,
    Tree.forestAt,Option.bind_some,← List.head?_eq_getElem?,s.top] at m;exact m rfl

theorem Slice.entry (s : Slice E T r) (e : T.entryAt ⟨c,i⟩ = some (p,F)) :
    E.entryAt ⟨loc r c,i⟩ = some (p,F) ∧ 0 < c.num 0 ∧ Last r F := by
  obtain ⟨a,w,u⟩ := Tree.colAt_of_entryAt e
  have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [w];rfl)
  have l := s.pos (c:=c) (by rw [R5Z.Phys.raw,w];exact List.ne_nil_of_mem (List.mem_of_getElem? u))
  refine ⟨by rw [Tree.entryAt,s.col m l];exact e,l,?_⟩
  have y := (s.last.atCol m).left;rw [R5Z.Phys.raw,w] at y
  exact y.height (List.mem_of_getElem? u)

theorem Slice.V (s : Slice E T r) : CondV (sub r T) := by
  apply (condV_iff_lt _).mpr
  rintro ⟨c,i⟩ _ p F e
  obtain ⟨q,G,t,rfl,_⟩ := sub_entry e
  obtain ⟨u,l,_⟩ := s.entry t
  have y := (condV_iff_lt _).mp s.legal.1 _ (mem_entry u) _ _ u
  change q < (loc r c).num 0 at y
  rw [loc_num] at y;change q-r < c.num 0;omega
end R5ZBTFirst
