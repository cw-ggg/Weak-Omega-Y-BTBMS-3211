import R5HighCheckMove

/-! 普通展开的实际倒序循环。先算完整拼接列，再在末头或后部填洞。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighCheck
open BTBMS BTBMS.Scan BTBMS.Closure
variable {k m r t d n : ℕ} {F A B Z : Forest} {Q U R : Column}

theorem Good.fill {i : ℕ} (h : Good k m (r+1) F) (hr : RouteOK_D3 i F)
    (num : r+1+routeNum_D3 i F = t) (rc : routeCol_D3 i F = Q)
    (g : Good k m (t+d) Z) (le : Z ≤ .node [Tree.mapCol (shiftVal r d) Q]) :
    Good k m (r+d+1) (Hole.fill ⟨F,i⟩ r d Z) ∧ Hole.fill ⟨F,i⟩ r d Z ≤ shift r d F := by
  have s := (routeOK_shift_D3 r d i F).mpr hr
  have l : Z ≤ .node [routeCol_D3 i (shift r d F)] := by rw [routeCol_shift_D3,rc]; exact le
  rw [Hole.fill_eq_put,show r+d+1 = r+1+d by omega]
  refine ⟨(h.shifted (by omega) d).put s ?_ l,put_le_D3 s l⟩
  rw [routeNum_shift_D3,show r+1+d+routeNum_D3 i F = t+d by omega]
  exact g

theorem merge {j : ℕ} (l : r < t) (hj : 1 ≤ j) (hq : Whole k m t Q) (hu : Whole k m r U)
    (bound : tops k t Q + tops k r U ≤ m) :
    Whole k m (r+j*(t-r)) (Tree.mapCol (shiftVal r ((j-1)*(t-r))) Q ++
      U.map fun x => (x.1,shift r (j*(t-r)) x.2)) := by
  have num : t + (j-1)*(t-r) = r+j*(t-r) := by
    cases j with
    | zero => omega
    | succ j => rw [Nat.add_sub_cancel,Nat.succ_mul]; omega
  rw [treeMapCol_eq_map]
  have v := hq.moved l.le ((j-1)*(t-r)) (shiftVal r ((j-1)*(t-r)))
  have e := (hq.1.move_eq l.le ((j-1)*(t-r)) (shiftVal r ((j-1)*(t-r)))).2
  rw [num] at v e
  apply v.join (hu.moved le_rfl _ id)
  rwa [e,(hu.1.move_eq le_rfl _ id).2]

theorem iterStep {sd : StopData} {rd : RootData} {j : ℕ} (hj : 1 ≤ j) (lt : sd.r < sd.t)
    (hq : Whole k m sd.t sd.Q) (hu : Whole k m sd.r U)
    (count : tops k sd.t sd.Q + tops k sd.r U ≤ m)
    (body : rd.owner = false →
      let Y := Tree.node (F.cols.drop (rd.idx+1))
      let i := sd.depth - rd.layer
      Good k m (sd.r+1) Y ∧ RouteOK_D3 i Y ∧ sd.r+1+routeNum_D3 i Y = sd.t ∧
        routeCol_D3 i Y = sd.Q ++ [(sd.r,Tree.empty)])
    (own : rd.owner = true → ∀ x, U.getLast? = some x →
      let i := sd.depth - rd.layer - 1
      RouteOK_D3 i x.2 ∧ sd.r+1+routeNum_D3 i x.2 = sd.t ∧
        routeCol_D3 i x.2 = sd.Q ++ [(sd.r,Tree.empty)])
    (g : Good k m (sd.t+j*(sd.t-sd.r)) Z)
    (le : Z ≤ .node [Tree.mapCol (shiftVal sd.r (j*(sd.t-sd.r))) (sd.Q ++ [(sd.r,Tree.empty)])]) :
    Good k m (sd.r+j*(sd.t-sd.r)) (ordStep sd rd F U j Z) := by
  have head := merge lt hj hq hu count
  unfold ordStep
  dsimp only
  split
  · rename_i yes
    apply single.mpr
    cases e : U.getLast? with
    | none =>
      have nil : U = [] := by simpa using e
      simpa only [nil,List.dropLast_nil,List.map_nil,List.append_nil,Option.map_none,
        Option.toList_none] using head
    | some x =>
      obtain ⟨hr,num,rc⟩ := own yes x e
      obtain ⟨a,b⟩ := (hu.2 _ (List.mem_of_getLast? e)).fill hr num rc g le
      obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp e
      rw [List.map_append,List.map_singleton,← List.append_assoc] at head
      rw [List.dropLast_concat,Option.map_some,Option.toList_some]
      exact (head.last b a).1
  · rename_i no
    obtain ⟨u,hr,num,rc⟩ := body (by simpa using no)
    exact cons head (u.fill hr num rc g le).1

theorem Good.ordinary (h : Good k m 0 A) (src : InL A) (kind : stepKind A = some .ordinary)
    (step : expand A n = some B) : Good k m 0 B := by
  obtain ⟨sd,rd,hs,hr,rfl,_⟩ := ord_output_D3 src kind step
  obtain ⟨lt,_,vu,vb,vo⟩ := ord_vdata_D3 src.1 hs hr
  obtain ⟨qc,qh,uc,uh,hb,ho⟩ := ord_hdata_D3 src.2.2.1 hs hr
  obtain ⟨route,cnum⟩ := stop_route_top_D3 hs
  obtain ⟨_,_,_,last,_⟩ := stopData_core hs
  have rc : routeCol_D3 sd.depth A = sd.Q ++ [(sd.r,Tree.empty)] := by simp [routeCol_D3,last]
  obtain ⟨sc,_,num,_⟩ := stopData_spec hs
  obtain ⟨_,_,idx,root,_,mem,cur,_⟩ := rootData_spec hs hr
  obtain ⟨_,atF,_⟩ := root_facts_D3 hs hr
  obtain ⟨C,atC⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff A _).mp mem)
  let F := (A.forestAt rd.col.path).getD Tree.empty
  let U := ((A.colAt rd.col).getD []).drop rd.cursor
  have q := (h.col sc).sub (List.sublist_append_left _ _)
  rw [← num] at q
  have c := h.col atC
  rw [root] at c
  have u : Whole k m sd.r U := by
    simpa only [U,atC,Option.getD_some] using c.sub (List.drop_sublist rd.cursor C)
  have bound : tops k sd.t sd.Q + tops k sd.r U ≤ m := by
    have cursorEq : rd.cursor = scanCount (keys sd.r C) (keys sd.t sd.Q) := by
      rw [cursor_eq_scanCount,cur,rootKeys,atC,root]; rfl
    have rem : tops k sd.r U = tops k sd.r C - tops k sd.t sd.Q := by
      simp only [U,atC,Option.getD_some,cursorEq,remaining c.1 q.1]
    rw [rem]
    have := c.1.2
    have := q.1.2
    omega
  have body : Good k m (sd.r+1) (.node (F.cols.drop (rd.idx+1))) := by
    rw [idx,← root]
    simpa only [F,atF,Option.getD_some] using h.body (a := rd.col) atF
  have loop := ordLoop_induct_D3 (step := ordStep sd rd F U)
    (P := fun j Z => Good k m (sd.t+j*(sd.t-sd.r)) Z ∧ HRel_D3 Z ∧
      Z ≤ .node [Tree.mapCol (shiftVal sd.r (j*(sd.t-sd.r))) (sd.Q ++ [(sd.r,Tree.empty)])])
    ?_ n Tree.empty ⟨Good.empty,hrel_empty_D3,empty_le_D3 _⟩
  · simp only [Nat.zero_mul,Nat.add_zero,shiftVal_zero_fun,treeMapCol_id_fun,id] at loop
    apply h.put route
    · rw [cnum,Nat.zero_add]; exact loop.1
    · rw [rc]; exact loop.2.2
  · rintro j Z hj ⟨g,e,l⟩
    have hh := hrel_ordStep_D3 (F := F) (k := j) qc qh uc uh (fun x hx => (vu x hx).1)
      (fun v => ⟨(vb v).1,(hb v).1,(hb v).2⟩)
      (fun v x hx => ⟨(vo v x hx).1,ho v x hx⟩) e l
    refine ⟨?_,hh.1,hh.2.le⟩
    have num : sd.t+(j-1)*(sd.t-sd.r) = sd.r+j*(sd.t-sd.r) := by
      cases j with
      | zero => omega
      | succ j => rw [Nat.add_sub_cancel,Nat.succ_mul]; omega
    rw [num]
    exact iterStep hj lt q u bound (fun v => ⟨body,(vb v).1,(vb v).2.2,(hb v).2⟩)
      (fun v x hx => ⟨(vo v x hx).1,(vo v x hx).2,ho v x hx⟩) g l

end R5HighCheck
