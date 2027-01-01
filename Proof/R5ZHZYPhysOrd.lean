import R5ZHZYPhysShift

/-! 真正的普通循环。按 k 从 n 到 0，把下一段插入根后正文或根列的末头附高。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYPhys
open BTBMS BTBMS.Scan BTBMS.Closure
variable {m b k : ℕ} {A B Z : Forest} {s : StopData} {u : RootData}

private def Phase (m b : ℕ) (s : StopData) (k : ℕ) (Z : Forest) : Prop :=
  All m b (s.t+k*(s.t-s.r)) Z ∧
  Z ≤ .node [Tree.mapCol (shiftVal s.r (k*(s.t-s.r))) (s.Q ++ [(s.r,.empty)])]

private theorem fill {j : ℕ} (p : Phase m b s k Z) (h : All m b (s.r+1) A)
    (hr : RouteOK_D3 j A) (hn : s.r+1+routeNum_D3 j A = s.t)
    (hc : routeCol_D3 j A = s.Q ++ [(s.r,.empty)]) :
    let d := k*(s.t-s.r)
    let H := Hole.fill ⟨A,j⟩ s.r d Z
    H ≤ shift s.r d A ∧ All m b (s.r+d+1) H := by
  intro d H
  have r := (routeOK_shift_D3 s.r d j A).mpr hr
  have l : Z ≤ .node [routeCol_D3 j (shift s.r d A)] := by
    rw [routeCol_shift_D3,hc];exact p.2
  unfold H
  rw [Hole.fill_eq_put]
  refine ⟨put_le_D3 r l,put j r ?_ ?_ l⟩
  · rw [show s.r+d+1 = s.r+1+d by omega]
    exact h.shifted (Nat.le_succ _) _ _
  rw [routeNum_shift_D3,show s.r+d+1+routeNum_D3 j A = s.t+d by omega]
  exact p.1

private theorem headGood {U : Column} (hk : 1 ≤ k) (hrt : s.r < s.t)
    (h : Fits m b (letters s.t s.Q ++ letters s.r U))
    (q : ∀ x ∈ s.Q, All m b (s.t+1) x.2) (v : ∀ x ∈ U, All m b (s.r+1) x.2) :
    Good m b (s.r+k*(s.t-s.r)) (Tree.mapCol (shiftVal s.r ((k-1)*(s.t-s.r))) s.Q ++
      U.map (donor s.r (k*(s.t-s.r))) ) := by
  refine ⟨shifted_seam h hrt k hk,fun x hx => ?_⟩
  rw [treeMapCol_eq_map] at hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have e : s.r+k*(s.t-s.r)+1 = s.t+1+(k-1)*(s.t-s.r) := by
      cases k with
      | zero => omega
      | succ k => rw [Nat.succ_mul,Nat.add_sub_cancel];omega
    rw [e];exact (q y hy).shifted (r:=s.r) (by omega) _ _
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [show s.r+k*(s.t-s.r)+1 = s.r+1+k*(s.t-s.r) by omega]
  exact (v y hy).shifted (Nat.le_succ _) _ _

private theorem phase_step (ha : InL A) (h : All m b 0 A) (hs : stopData A = some s)
    (hu : rootData A = some u) (hk : 1 ≤ k) (p : Phase m b s k Z) :
    Phase m b s (k-1) (ordStep s u ((A.forestAt u.col.path).getD .empty)
      (((A.colAt u.col).getD []).drop u.cursor) k Z) := by
  obtain ⟨hrt,_,v,body,own⟩ := ord_vdata_D3 ha.1 hs hu
  obtain ⟨_,_,_,_,bh,oh⟩ := ord_hdata_D3 ha.2.2.1 hs hu
  refine ⟨?_,(ordStep_lt_D3 (fun x hx => (v x hx).1)).le⟩
  obtain ⟨cs,_,ht,_⟩ := stopData_spec hs
  obtain ⟨_,_,idx,num,_,mem,_⟩ := rootData_spec hs hu
  obtain ⟨R,hr⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff A u.col).mp mem)
  have tq := h _ _ cs
  rw [←ht,letters,List.map_append] at tq
  have tr := h _ _ hr
  rw [num] at tr
  have seam := root_appending_start (Q:=s.Q) (t:=s.t) tr (Fits.init tq)
  have start := rootAppendingStart_of_rootData hs hu
  rw [hr,Option.getD_some] at start
  rw [start] at seam
  have donorAll : ∀ x ∈ R.drop u.cursor, All m b (s.r+1) x.2 := by
    rw [←num]; exact fun x e => spxAll_height h hr x (List.mem_of_mem_drop e)
  have queryAll : ∀ x ∈ s.Q, All m b (s.t+1) x.2 := by
    rw [ht]; exact fun x e => spxAll_height h cs x (List.mem_append_left _ e)
  have head := headGood (s:=s) hk hrt seam queryAll donorAll
  have e : s.t+(k-1)*(s.t-s.r) = s.r+k*(s.t-s.r) := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.succ_mul,Nat.add_sub_cancel];omega
  rw [e,hr,Option.getD_some]
  unfold ordStep
  simp only
  split
  · rename_i owner
    rw [all_one]
    cases last : (R.drop u.cursor).getLast? with
    | none =>
      have he : R.drop u.cursor = [] := by simpa using last
      rw [he] at head
      simpa only [he,List.dropLast_nil,List.map_nil,Option.map_none,Option.toList_none,
        List.append_nil] using head
    | some x =>
      have last' : (((A.colAt u.col).getD []).drop u.cursor).getLast? = some x := by
        rw [hr];exact last
      obtain ⟨route,n⟩ := own owner x last'
      have g := fill p (donorAll x (List.mem_of_getLast? last)) route n (oh owner x last')
      obtain ⟨L,eL⟩ := List.getLast?_eq_some_iff.mp last
      rw [eL,List.map_append,List.map_cons,List.map_nil,←List.append_assoc] at head
      rw [eL,List.dropLast_concat,Option.map_some,Option.toList_some]
      exact head.lower g.1 g.2
  · rename_i owner
    have hn : u.owner = false := by simpa using owner
    obtain ⟨_,hg,_,_,_,_⟩ := root_facts_D3 hs hu
    obtain ⟨route,_,n⟩ := body hn
    have g := (h.inside hg).drop (u.idx+1)
    have hj : 0 + (u.col.path.map (·.1 + 1)).sum + (u.idx+1) = s.r+1 := by
      simp only [ColAddr.num] at num;omega
    rw [hj] at g
    rw [all_cons]; refine ⟨head,?_⟩
    rw [← spx_eta]
    rw [hg,Option.getD_some] at route n ⊢
    have hc := (bh hn).2
    rw [hg,Option.getD_some] at hc
    exact (fill p g route n hc).2

theorem ordinary {n : ℕ} (ha : InL A) (h : All m b 0 A) (ho : stepKind A = some .ordinary)
    (e : expand A n = some B) : All m b 0 B := by
  obtain ⟨s,u,hs,hu,rfl,_⟩ := ord_output_D3 ha ho e
  obtain ⟨route,num⟩ := stop_route_top_D3 hs
  obtain ⟨_,_,_,last,_⟩ := stopData_core hs
  refine put s.depth route h ?_ ?_
  · have z : Phase m b s 0 (ordZ A s u n) :=
      ordLoop_induct_D3 (P:=Phase m b s) (fun _ _ hk p => phase_step ha h hs hu hk p)
        n .empty ⟨all_empty _ _ _,empty_le_D3 _⟩
    rw [Nat.zero_add,num];simpa using z.1
  · rw [routeCol_D3,last,Option.getD_some]
    exact (ordZ_lt_D3 ha.1 hs hu n).le
end R5ZHZYPhys
