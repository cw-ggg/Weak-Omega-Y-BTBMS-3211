import R5WRenderStd
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRender
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open R5WKeys (column expr Token Tape spool spool_cells traverse traverse_eq tape)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WHistory R5WPool R5WBranches
open R5WMixedRows (terminal)
variable {m : ℕ}

theorem source_std {i : ℕ} (ne : terminal StdM m i ≠ StdM.zero) :
    ∃ E : Forest, terminal StdM m i = R5WBranches.code E ∧ InL E := by
  have tr : ∃ t, terminal StdM m i = encode t ∧ Relation.TransGen TBMSY.BTBMS.NER.Raw.Step t (WeakE.Fn m) := by
    rw [terminal,frame_std,StdM.right_pair,time,compute_std,List.take_length] at ne ⊢
    cases a : TBMSY.BTBMS.NER.Raw.walk (WeakE.Fn m) (R5WHistory.script i) with
    | none => rw [a] at ne;exact (ne rfl).elim
    | some t =>
      refine ⟨t,rfl,?_⟩
      rw [R5WHistory.script,TBMSY.BTBMS.NER.Raw.walk] at a
      split at a
      · contradiction
      next ne =>
        obtain ⟨z,hz,hx⟩ := Option.bind_eq_some_iff.mp a
        exact .tail' (TBMSY.BTBMS.NER.Raw.walk_path hx) ⟨ne,_,hz⟩
  obtain ⟨_,eq,path⟩ := tr
  obtain ⟨E,rfl,std,_⟩ := R5WColors.descendants path
  exact ⟨E,eq,std_inL std⟩

theorem stack_std {E : Forest} {b y s : ℕ} (t : Listed StdM (R5WBranches.code E) b s)
    (u : Attached StdM s b y s) : ∃ π p F, Context E π p F ∧ b = List.length p ∧
      y = R5WBranches.code F ∧ s = lineCode p F := by
  obtain ⟨j,h,e⟩ := t
  obtain ⟨d,_,g⟩ := u
  rw [len_std,index_cells,List.length_map] at h
  rw [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some] at e
  obtain ⟨π,p,F,v,eq⟩ := realized (List.getElem_mem h)
  rw [eq,ticket] at e
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp e
  refine ⟨π,p,F,v,rfl,?_,rfl⟩
  obtain ⟨Y,rfl⟩ : ∃ Y : TBMS.Native.Expr, encode Y = y := ⟨_,encode_ofNat y⟩
  rw [stack_len,List.length_append,add_std,len_expr] at d
  apply congrArg encode
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  apply List.ext_getElem (Nat.add_left_cancel d.symm)
  intro i l t
  have z := g i (by rw [len_expr];exact l)
  rw [add_std,stack_get (c := (enc F).columns[i]) (by
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem t]),
    get_expr _ _ l] at z
  exact encode_injective z.symm

theorem inspect_std (m h s z k j : ℕ) : InspectAt StdM m h s z k j := by
  rintro ⟨ne,t,u,l⟩
  obtain ⟨E,e,src⟩ := source_std ne
  rw [e] at t
  obtain ⟨π,p,F,v,b,y,rfl⟩ := stack_std t u
  rw [y,R5WBranches.length] at l
  have q : R5WFreeze.phys StdM z = p.length + R5WBranches.col StdM z := by
    change add StdM (base StdM z) _ = _
    rw [b,add_std]
  dsimp only
  rw [q,entire_std src v l]
  refine ⟨layout_std src v l y b rfl _ _,fun h => covered_std src v l ?_⟩
  rwa [R5WFreeze.row,y,cellAt l] at h

def check (m : ℕ) : Extra m where
  check A := scan A m
  pr := scan_pr m
  std _ _ _ _ := inspect_std _ _ _ _ _ _
end
end R5WRender
