import R5ZPaste
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

abbrev off (A : Forest) := A.cols.length - 1
abbrev ren (A : Forest) := shiftVal 1 (off A)
abbrev spot (A : Forest) := underCol (outer A.cols.length)
abbrev Present (A : Forest) := 0 < A.cols.length

theorem positive (s : Strong x.val.val) : Present x.val.val :=
  width_pos (R5Global.Ordinary.positive ((strong_raw _).mp s).1)

theorem pos_num (h : Present A) (a : ColAddr) :
    (spot A a).num 0 = a.num 0 + 1 + off A := by
  rw [spot,num_underCol,outer_num];unfold Present at h;unfold off;omega

theorem ren_pos (h : Present A) (i : ℕ) : ren A (i+1) = A.cols.length + i := by
  unfold Present at h;unfold ren off;rw [shiftVal,if_pos (by omega)];omega

theorem spot_col (A d : Forest) (a : ColAddr) :
    (adjoin A d).colAt (spot A a) = (d.colAt a).map (Tree.mapCol (ren A)) := by
  have e : (adjoin A d).colAt (spot A a) = (shift 1 (off A) d).colAt a := by
    obtain ⟨π,j⟩ := a
    cases π with
    | nil => simp [adjoin,spot,underCol,Tree.colAt,Tree.forestAt,off,Tree.cols,List.getElem?_append_right (Nat.le_add_right _ _)]
    | cons r π =>
      obtain ⟨i,k⟩ := r
      conv_rhs => rw [← node_cols (shift _ _ d)]
      simp [adjoin,spot,underCol,colAt_node_cons,off,List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [e,shift,Tree.colAt,ker_forestAt_map,Tree.colAt];cases d.forestAt a.path <;> simp [ker_map_cols,ren]

theorem spot_mem (A d : Forest) (a : ColAddr) : (spot A a) ∈ (adjoin A d).colAddrs ↔ a ∈ d.colAddrs := by
  rw [Tree.mem_colAddrs_iff,spot_col,Tree.mem_colAddrs_iff,Option.isSome_map]

theorem spot_raw (A d : Forest) (a : ColAddr) :
    R5Z.Phys.raw (adjoin A d) (spot A a) = Tree.mapCol (ren A) (R5Z.Phys.raw d a) := by
  rw [R5Z.Phys.raw,R5Z.Phys.raw,spot_col];cases d.colAt a <;> rfl

theorem spot_parents (A d : Forest) (a : ColAddr) :
    parents (adjoin A d) (spot A a) = (parents d a).map (ren A) := by
  rw [parents,← R5Z.Phys.raw,spot_raw,treeMapCol_eq_map,List.map_map,parents,List.map_map];rfl

theorem spot_suffix (A d : Forest) (a : ColAddr) :
    localSuffix (adjoin A d) (spot A a) = shift 1 (off A) (localSuffix d a) := by
  have e : localSuffix (adjoin A d) (spot A a) = localSuffix (shift 1 (off A) d) a := by
    obtain ⟨π,j⟩ := a
    cases π with
    | nil => simp [adjoin,spot,underCol,localSuffix,Tree.forestAt,off,Tree.cols,← List.drop_drop]
    | cons r π =>
      obtain ⟨i,k⟩ := r
      simp [adjoin,spot,underCol,localSuffix,Tree.forestAt,off,Tree.cols,List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [e,localSuffix,localSuffix,shift,ker_forestAt_map,shift];cases d.forestAt a.path <;>
    simp [Tree.map,Tree.empty,treeMapCols_eq_map,ker_map_cols,List.map_drop]
  simp [Tree.cols]

def Left (A : Forest) (c : ColAddr) : Prop :=
  match c.path with
  | [] => c.col < A.cols.length
  | (j,_) :: _ => j < A.cols.length

theorem side (A : Forest) (c : ColAddr) : Left A c ∨ ∃ a, c = spot A a := by
  obtain ⟨π,j⟩ := c
  cases π with
  | nil =>
    rcases lt_or_ge j A.cols.length with l|l
    · exact .inl l
    exact .inr ⟨⟨[],j-A.cols.length⟩,by simp [spot,underCol,Nat.add_sub_of_le l]⟩
  | cons r π =>
    obtain ⟨i,k⟩ := r
    rcases lt_or_ge i A.cols.length with l|l
    · exact .inl l
    exact .inr ⟨⟨(i-A.cols.length,k)::π,j⟩,by simp [spot,underCol,Nat.add_sub_of_le l]⟩

theorem Left.col (l : Left A c) (d : Forest) : (adjoin A d).colAt c = A.colAt c := by
  obtain ⟨π,j⟩ := c
  cases π with
  | nil =>
    change j < A.cols.length at l
    exact List.getElem?_append_left l
  | cons r π =>
    obtain ⟨i,k⟩ := r
    change i < A.cols.length at l
    conv_rhs => rw [← node_cols A]
    simp [adjoin,colAt_node_cons,List.getElem?_append_left l]

theorem Left.stack (l : Left A c) (t : c.OnStack o) : Left A o := by
  obtain ⟨π,j⟩ := c
  obtain ⟨ρ,r⟩ := o
  rcases t with ⟨i,v,w,h,e,u⟩|⟨e,h⟩
  · change ρ = π.take i at e;subst ρ
    cases π with
    | nil => simp at h
    | cons s π =>
      obtain ⟨m,b⟩ := s
      cases i with
      | zero => simp at h;change m < A.cols.length at l;change r ≤ v at u;change r < A.cols.length;omega
      | succ i => exact l
  change ρ = π at e;subst ρ
  cases π with
  | nil => exact lt_trans h l
  | cons s π => exact l

theorem spot_resolve (A : Forest) (h : a.resolve 0 i = some o) :
    (spot A a).resolve 0 (A.cols.length+i) = some (spot A o) := by
  obtain ⟨s,n⟩ := (ColAddr.resolve_spec _ _ _ _).mp h
  exact (ColAddr.resolve_spec _ _ _ _).mpr ⟨(onStack_underCol _ _ _).mpr (.inr ⟨o,s,rfl⟩),by
    rw [spot,num_underCol,outer_num,n]⟩
end R5ZBTAdmit
