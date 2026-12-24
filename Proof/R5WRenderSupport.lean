import R5WRenderLayout
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRender
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open R5WKeys (column expr Token Tape spool spool_cells traverse traverse_eq tape)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WHistory (kept_std)
variable {E : Forest} {a : ColAddr} {k : ℕ}

theorem points (E : Forest) (w : Token) (h : w ∈ traverse (enc E)) (l : w.1 = 2) :
    ∃ e x, E.entryAt e = some x ∧ w.2 = x.1+1 := by
  match E with
  | .node cs =>
    rw [traverse_eq,columns,Tree.cols,List.flatMap_map,List.mem_flatMap] at h
    obtain ⟨c,hc,v⟩ := h
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at v
    rcases v with (rfl|v)|rfl
    · contradiction
    · simp only [tape,entries,List.flatMap_map,List.mem_flatMap] at v
      obtain ⟨⟨p,F⟩,e,g⟩ := v
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp e
      simp only [R4Validity.cell,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at g
      rcases g with rfl|g|rfl
      · exact ⟨⟨⟨[],i⟩,j⟩,(p,F),by rw [entryAt_nil_D3,hi,Option.bind_some];exact hj,rfl⟩
      · obtain ⟨⟨⟨ρ,u⟩,b⟩,x,f,d⟩ := points F w g l
        exact ⟨⟨⟨(i,j)::ρ,u⟩,b⟩,x,by rw [entryAt_cons_D3,hi,Option.bind_some,hj,Option.bind_some];exact f,d⟩
      contradiction
    contradiction
termination_by sizeOf E
decreasing_by
  have b := List.sizeOf_lt_of_mem (List.mem_iff_getElem?.mpr ⟨_,hi⟩)
  have d := List.sizeOf_lt_of_mem (List.mem_iff_getElem?.mpr ⟨_,hj⟩)
  simp at d ⊢;omega

theorem translate (src : InL E) (ma : a ∈ E.colAddrs) {j n : ℕ} {c : BTBMS.Column} {x : Cell}
    (ht : (residual E a k).cols[j]? = some c) (slot : c[n]? = some x) :
    let u : ColAddr := ⟨a.path,a.col+j⟩
    u ∈ blockCols E a ∧ ∃ d m, E.colAt u = some d ∧ d[m]? = some x ∧ (u = a → k ≤ m) := by
  rcases Nat.eq_zero_or_pos j with rfl|l
  · simp only [Nat.add_zero]
    obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp ma)
    have e : (R5KRank.rows E a)[a.col]? = some d := by
      rw [R5KRank.rows,List.getElem?_take_of_lt (row_stop src ma)]
      rw [Tree.colAt] at h
      cases v : E.forestAt a.path <;> simp_all
    simp only [residual,rtF_G5,Tree.cols,List.getElem?_cons_zero,List.getD_eq_getElem?_getD,e,
      Option.getD_some,Option.some.injEq] at ht
    subst c
    exact ⟨block_mem.mpr ⟨ma,.refl⟩,d,k+n,h,by simpa only [List.getElem?_drop] using slot,fun _ => by omega⟩
  have h : (R5WBranches.cleared E a).cols[j]? = some c := by
    cases j with
    | zero => omega
    | succ j => exact ht
  obtain ⟨mem,eq⟩ := (R5WBranches.body_row src l).mp h
  exact ⟨mem,_,_,eq,slot,fun e => by have := congrArg ColAddr.col e;dsimp at this;omega⟩

theorem belongs (src : InL E) (ma : a ∈ E.colAddrs) (e : EntryAddr) (x : Cell)
    (h : (residual E a k).entryAt e = some x)
    (keep : ∀ n, k ≤ n → (parents E a)[n]? = some x.1 → cursor (actualKeys E a) R5KRank.one ≤ n)
    (lt : x.1 < a.num 0) : R5KRank.Old E a x.1 := by
  obtain ⟨⟨ρ,j⟩,n⟩ := e
  change (Tree.node (residual E a k).cols).entryAt _ = some x at h
  cases ρ with
  | nil =>
    rw [entryAt_nil_D3] at h
    obtain ⟨c,ht,slot⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mem,d,m,eq,atX,l⟩ := translate src ma ht slot
    have p : (parents E ⟨a.path,a.col+j⟩)[m]? = some x.1 := by
      simp only [Scan.parents,eq,Option.getD_some,List.getElem?_map,atX,Option.map_some]
    exact support src mem p lt fun g => keep m (l g) (g ▸ p)
  | cons z ρ =>
    obtain ⟨r,s⟩ := z
    rw [entryAt_cons_D3] at h
    obtain ⟨_,ht,sub⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,slot⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨mem,d,m,atC,atM,_⟩ := translate src ma hu slot
    let c : ColAddr := ⟨a.path ++ (a.col+r,m)::ρ,j⟩
    have atX : E.entryAt ⟨c,n⟩ = some x := by
      unfold Tree.colAt at atC
      obtain ⟨⟨cs⟩,w,b⟩ := Option.bind_eq_some_iff.mp atC
      simp only [Tree.entryAt,Tree.colAt,c,Tree.forestAt_append,w,Option.bind_some]
      change (Tree.node cs).entryAt ⟨⟨(a.col+r,m)::ρ,j⟩,n⟩ = some x
      change cs[a.col+r]? = some d at b
      rw [entryAt_cons_D3,b,Option.bind_some,atM,Option.bind_some];exact sub
    obtain ⟨_,hv,_⟩ := Tree.colAt_of_entryAt atX
    have mc := (Tree.mem_colAddrs_iff E c).mpr (by rw [hv];rfl)
    have inside := (inner_iff (a := a) (j := a.col+r) (m := m) (xs := ρ) src rfl mc).mpr ((row_iff src).mp mem)
    apply support src inside (i := n) (by rw [parents_getElem?,atX];rfl) lt
    intro e
    have := congrArg (fun z => z.path.length) e
    simp [c] at this
end
end R5WRender
