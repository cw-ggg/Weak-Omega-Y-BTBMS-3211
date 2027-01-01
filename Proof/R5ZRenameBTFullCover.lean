import R5ZRenameBTFullRoot
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 装入这段的所有相对地址均满足列规则，包括任意深度附高。 -/
def Cover (F : Forest) (z : ColAddr) (ds : List Column) :=
  ∀ w ∈ (Tree.node ds : Forest).colAddrs, Rule F (underCol z w)

theorem append_cover (l : Cover F z cs) (h : Cover F (past z cs.length) ds) : Cover F z (cs ++ ds) := by
  rintro ⟨π,i⟩ m
  rw [Tree.mem_colAddrs_iff] at m
  cases π with
  | nil =>
    change (cs ++ ds)[i]?.isSome at m
    rcases lt_or_ge i cs.length with k|k
    · rw [List.getElem?_append_left k] at m
      exact l (outer i) ((Tree.mem_colAddrs_iff _ _).mpr m)
    rw [List.getElem?_append_right k] at m
    have a := h (outer (i-cs.length)) ((Tree.mem_colAddrs_iff _ _).mpr m)
    rw [past,underCol_assoc_D7] at a
    simp only [underCol,Nat.add_sub_of_le k] at a;exact a
  | cons u π =>
    obtain ⟨j,k⟩ := u
    rw [colAt_node_cons] at m
    rcases lt_or_ge j cs.length with t|t
    · rw [List.getElem?_append_left t] at m
      exact l ⟨(j,k)::π,i⟩ (by rw [Tree.mem_colAddrs_iff,colAt_node_cons];exact m)
    rw [List.getElem?_append_right t] at m
    have a := h ⟨(j-cs.length,k)::π,i⟩ (by rw [Tree.mem_colAddrs_iff,colAt_node_cons];exact m)
    rw [past,underCol_assoc_D7] at a
    simp only [underCol,Nat.add_sub_of_le t] at a;exact a

theorem nil_cover (F : Forest) (z : ColAddr) : Cover F z [] := by
  intro w m;rw [Tree.mem_colAddrs_iff,show (Tree.node [] : Forest) = .empty from rfl,spx_colAt_empty] at m
  contradiction

theorem single_cover {C : Column} (a : Rule F z)
    (h : ∀ i e, C[i]? = some e → Cover F (underCol z (down i)) e.2.cols) : Cover F z [C] := by
  rintro ⟨π,i⟩ m
  rw [Tree.mem_colAddrs_iff] at m
  cases π with
  | nil =>
    change [C][i]?.isSome at m
    cases i with
    | zero => exact a
    | succ => simp at m
  | cons v π =>
    obtain ⟨j,k⟩ := v
    rw [colAt_node_cons] at m
    cases j with
    | succ => simp at m
    | zero =>
      change (C[k]?.bind (fun x => x.2.colAt ⟨π,i⟩)).isSome at m
      obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp m
      obtain ⟨e,g,d⟩ := Option.bind_eq_some_iff.mp t
      have y := h k _ g ⟨π,i⟩ (by rw [R5ZPaste.node_cols];exact col_mem d)
      rw [underCol_assoc_D7] at y
      cases π with
      | nil => simpa [underCol,down] using y
      | cons x π => cases x;simpa [underCol,down] using y

theorem unmap {C : Column} (h : (shift 0 r Y).colAt c = some C) : c ∈ Y.colAddrs := by
  rw [Tree.mem_colAddrs_iff,Tree.colAt];rw [Tree.colAt] at h
  rw [shift,ker_forestAt_map] at h
  obtain ⟨_,v,b⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp v
  rw [ker_map_cols,List.getElem?_map] at b
  rw [e,Option.bind_some];exact Option.isSome_iff_exists.mpr ((Option.map_eq_some_iff.mp b).imp (fun _ t => t.1))

theorem paint_mem (p r : ℕ) (h : c ∈ (Tree.node (paintAll r p Y.cols) : Forest).colAddrs) :
    c ∈ Y.colAddrs := by
  obtain ⟨π,i⟩ := c
  rw [Tree.mem_colAddrs_iff] at h ⊢
  cases π with
  | nil =>
    change (paintAll r p Y.cols)[i]?.isSome at h
    rw [paintAll,List.getElem?_map,Option.isSome_map] at h;exact h
  | cons x π =>
    obtain ⟨j,k⟩ := x
    rw [colAt_node_cons,paintAll,List.getElem?_map] at h
    obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨e,g,d⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨C,u,b⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨a,v,rfl⟩ := Option.map_eq_some_iff.mp u
    by_cases n : a = []
    · subst a;rw [paint_nil] at b
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? b)
      rw [spx_colAt_empty] at d;contradiction
    rw [paint_ne n,raiseCol,treeMapCol_eq_map,List.getElem?_map] at b
    obtain ⟨⟨q,H⟩,w,rfl⟩ := Option.map_eq_some_iff.mp b
    rw [Tree.colAt_cons,v,Option.bind_some,w,Option.bind_some]
    exact (Tree.mem_colAddrs_iff _ _).mp (unmap (Y:=H) (r:=r) d)
end R5ZRenameBTFull
