import R5ZRaiseImageBTLocal

/-! 同 R5ZSupportBT.cap_best 的归根论证，整表用无末笔例外的平移。 -/
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZZoneBTRun R5ZBTZone
open R5WReselectReview (Cut)
variable {n i j k p r : ℕ} {E F : Forest} {m : Mark} {u v : Stack} {a : Column}
  {q : List Key}

theorem direct_visit (a : m ∈ visits (n+1) (rebuildHead F)) :
    m.value = primary (rebuildHead F) ∨ ∃ w ∈ visits (n+1) (.node F.cols.tail),
    m.before = whole doubleRoot :: w.before.map (move Nat.succ) ∧
    m.current = Tree.mapCol Nat.succ w.current ∧ Copy w.rest m.rest := by
  obtain ⟨bs,c,cs,e,z⟩ := visit_iff.mp a
  rw [rebuildHead,Tree.cols,body] at e
  cases bs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    rcases z with ⟨es,p,G,r,u,eq,v,rfl⟩|⟨_,rfl⟩
    · have mem : (p,G) ∈ doubleRoot := by rw [eq];simp
      simp [doubleRoot,lowRoot] at mem
      exact (visit_nonempty v mem.2).elim
    exact .inl rfl
  | cons d bs =>
    obtain ⟨rfl,h⟩ := List.cons.inj e
    rw [← show (Tree.map Nat.succ (.node F.cols.tail)).cols = F.cols.tail.map (Tree.mapCol Nat.succ) by rw [ker_map_cols];rfl] at h
    have t : ∃ b ∈ visits (n+1) (Tree.map Nat.succ (.node F.cols.tail)), m = b.extend [whole doubleRoot] := by
      rcases z with ⟨es,p,G,r,u,eq,v,rfl⟩|⟨l,rfl⟩
      · exact ⟨u.extend (bs.map R5ZSupportBT.whole ++ [active es p]),visit_iff.mpr ⟨_,_,_,h,.inl ⟨_,_,_,_,_,eq,v,rfl⟩⟩,rfl⟩
      exact ⟨⟨bs.map R5ZSupportBT.whole,c,.node cs⟩,visit_iff.mpr ⟨_,_,_,h,.inr ⟨l,rfl⟩⟩,rfl⟩
    obtain ⟨b,u,rfl⟩ := t
    obtain ⟨w,y,g,j,b⟩ := copy_visit (F:=.node F.cols.tail) (.inl rfl) u
    exact .inr ⟨_,y,congrArg (whole doubleRoot :: ·) g,j,b⟩

theorem direct_primary {x : Cut} (c : R5Global.Ordinary.Clean x) : primary (rebuildHead x.val.val) = x.val.val := by
  have y : Tree.node (body x.val.val) = shift 0 1 (.node x.val.val.cols.tail) := by
    rw [shift_succ,Tree.map,treeMapCols_eq_map]
  rw [primary,rebuildHead,Tree.cols,List.tail_cons,y,material,remove_shift,root_tail (head_empty c)]

theorem direct_block {x : Cut} (c : R5Global.Ordinary.Clean x) : DoubleBlock (rebuildHead x.val.val) := by
  refine ⟨rfl,?_⟩
  intro C m
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  cases a with
  | nil => obtain ⟨_,v,n⟩ := clean_cols c;rw [v,List.tail_cons] at j;exact (n j).elim
  | cons e a => exact decide_eq_true (show 1 ≤ e.1+1 by omega)

theorem direct_best {x : Cut} (c : R5Global.Ordinary.Clean x) : best (rebuildHead x.val.val) = x.val.val := by
  have h := direct_primary c
  refine le_antisymm (best_le.mpr ⟨root_min c,?_⟩) (h.ge.trans (best_primary (direct_block c)))
  intro m a p
  rcases direct_visit a with y|⟨w,b,g,f,t⟩
  · exact (y.trans h).le
  obtain ⟨e,last,d⟩ := any_true.mp p
  rw [f,treeMapCol_eq_map,List.getLast?_map] at last
  obtain ⟨v,j,rfl⟩ := Option.map_eq_some_iff.mp last
  have l := of_returns d
  have num : m.before.length+1 = 1+w.before.length+1 := by rw [g,List.length_cons,List.length_map];omega
  rw [num,g,f] at l
  have succ : Nat.succ = shiftVal 0 1 := by funext a;simp [shiftVal]
  rw [succ,amount_move 1 (Nat.zero_le _),← succ] at l
  have u := undo_walk l
  have r : x.val.val.cols = [[]] ++ (Tree.node x.val.val.cols.tail).cols := by
    obtain ⟨cs,y,_⟩ := clean_cols c;rw [y];rfl
  have k := from_visit c r (by decide) b j u
  change w.rest < shift 0 (1+w.before.length) _ at k
  rw [Mark.value,material_le (head_empty c),num]
  have y := (shift_lt_shift 0 1).mpr k
  rw [shift_succ w.rest] at y
  have z := gap_comp (x:=0) (u:=0) (z:=1+w.before.length) 1 (by decide) (by omega)
    (.node x.val.val.cols.tail)
  rw [Nat.sub_zero,Nat.sub_zero] at z
  rw [← z];exact t.le.trans y.le

theorem real {x : Cut} (s : Strong x.val.val) : RealHead (rebuildHead x.val.val) := by
  have c := ((strong_raw _).mp s).1
  refine ⟨R5ZRenameBT.from_bound (direct_block c) (local_head s) ⟨x,(direct_best c).le⟩,?_,?_⟩
  · intro m
    obtain ⟨C,j,v⟩ := List.mem_map.mp m
    have r := congrArg (Tree.mapCol Nat.pred) v
    rw [pred_col] at r
    rw [r] at j;exact s.2 (List.mem_of_mem_tail j)
  intro m
  obtain ⟨C,_,v⟩ := List.mem_map.mp m
  have j : (0,Tree.empty) ∈ Tree.mapCol Nat.succ C := by rw [v];exact .tail _ (.head _)
  simp [treeMapCol_eq_map] at j
end R5ZRaiseImageBT
