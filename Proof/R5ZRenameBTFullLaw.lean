import R5ZRenameBTFullJoin
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem root_table (X : Forest) : adjoin rootBT X = .node ([]::X.cols) := by
  rw [adjoin,show (rootBT.cols.length-1) = 0 from rfl,shift_zero];rfl

theorem root_place (l : Align R [some 0] [some 0] id 1 X.cols Y.cols) :
    Place R (adjoin rootBT X) (adjoin rootBT Y) (outer 0) (outer 0) [] [] id 0 [] := by
  rw [root_table,root_table]
  refine ⟨⟨⟨fun _ _ => rfl,fun _ _ _ _ k => k⟩,by simp,by simp⟩,rfl,rfl,rfl,rfl,?_⟩
  have e : Move [some 0] [some 0] id [some 0] [some 0] (extend [] [] id) 0 0 0 0 := by
    refine ⟨by decide,by decide,rfl,rfl,fun _ h => h,?_⟩
    intro p h;have t : p < 1 := h.lt;obtain rfl : p = 0 := by omega
    rfl
  have j := relocate l e 1
  have a (X : Forest) : colsUp 0 0 X.cols = X.cols := by
    have g := congrArg Tree.cols (shift_zero 0 (.node X.cols));rw [ker_shift_node] at g;exact g
  rw [a,a] at j;exact j

theorem base_entry (a : Law (adjoin rootBT X)) (l : Align R [some 0] [some 0] id 1 X.cols Y.cols) :
    Entry R (adjoin rootBT X) (adjoin rootBT Y) (outer 1) (outer 1) [some 0] [some 0] id := by
  refine entry_direct a.legal ?_ root_link rfl rfl ⟨0,rfl⟩ rfl ⟨0,rfl⟩ rfl
  intro p h
  have t : p < 1 := h.lt;obtain rfl : p = 0 := by omega
  exact ⟨outer 0,outer 0,[],[],id,0,[],same_resolve [] (by decide : 0 < 1),same_resolve [] (by decide : 0 < 1),
    ⟨by decide,by decide,fun _ y => (Nat.not_lt_zero _ y.lt).elim,fun _ _ => rfl⟩,root_place l,rfl,fun _ y => y⟩

theorem root_rule_empty (F : Forest) (e : F.colAt (outer 0) = some []) : Rule F (outer 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [Tree.entryAt,e]
  · simp [Tree.entryAt,e]
  · simp [R5Z.Phys.raw,e]
  · simp [parents,e]
  · simp [Tree.entryAt,e]
  intro _ _ _ _ _ _ _ r;have t := ColAddr.resolve_lt r;rw [outer_num] at t;omega

theorem aligned_local (u : Supplied X) (l : Align R [some 0] [some 0] id 1 X.cols Y.cols)
    (ord : Preserves R) (real : Genuine R) : Local Y := by
  have a := law u
  have k (X : Forest) : (localSuffix (adjoin rootBT X) (outer 1)).cols = X.cols := by rw [root_table];rfl
  have h := cover ord real a l (base_entry a l) (k _) (k _)
  apply local_of_rules
  intro c m
  rcases R5ZBTAdmit.side rootBT c with left|⟨z,rfl⟩
  · have j := left.col Y
    rw [Tree.mem_colAddrs_iff,j] at m
    obtain ⟨π,i⟩ := c
    cases π with
    | nil =>
      change i < 1 at left;obtain rfl : i = 0 := by omega
      exact root_rule_empty _ j
    | cons x π =>
      obtain ⟨i,k⟩ := x;change i < 1 at left;obtain rfl : i = 0 := by omega
      simp [rootBT,colAt_node_cons] at m
  exact h z (by rw [R5ZPaste.node_cols];exact (R5ZBTAdmit.spot_mem _ _ _).mp m)
end R5ZRenameBTFull
