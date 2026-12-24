import R5WMixedCode

/-! Restore the single old parent and all true offsets, including in attached heights. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WMixedRows
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies R5WMixed
noncomputable section
variable {E : Forest} {a t c : ColAddr} {i q : Nat}

theorem early (src : InL E) (closed : out E a = none) (step : up E t = some a)
    (m : c ∈ blockCols E t) (par : (parents E c)[i]? = some q) (lt : q < t.num 0) :
    q = a.num 0 := by
  obtain ⟨p,hp,res⟩ := Option.bind_eq_some_iff.mp step
  have path : Path E (actualKeys E) t one p q := by
    by_cases eq : c = t
    · subst c
      exact row_path src one_noninc (Nat.zero_le _) hp par (fun _ => first_cut hp)
    obtain ⟨r,reply,path⟩ := support src m par lt (fun h => (eq h).elim)
    rw [Scan.resp_eq_parents] at reply
    exact (row_path src one_noninc (Nat.zero_le _) hp reply (fun _ => first_cut hp)).trans path
  rw [ColAddr.resolve_num res]
  rcases Relation.ReflTransGen.cases_head path with e|⟨_,⟨b,h,f⟩,_⟩
  · exact e.symm
  obtain rfl := Option.some.inj (res.symm.trans h)
  cases closed.symm.trans f

theorem support_slice (src : InL E) (closed : out E a = none) (step : up E t = some a)
    (e : EntryAddr) (x : Cell) (h : (slice E t).entryAt e = some x) :
    x.1 < t.num 0 → x.1 = a.num 0 := by
  have bound (c : ColAddr) (n : Nat) (mem : c ∈ blockCols E t)
      (atC : E.entryAt ⟨c,n⟩ = some x) : x.1 < t.num 0 → x.1 = a.num 0 :=
    early src closed step mem (i := n) (by rw [parents_getElem?,atC];rfl)
  obtain ⟨⟨ρ,j⟩,n⟩ := e
  have eq : slice E t = .node (slice E t).cols := by cases slice E t; rfl
  rw [eq] at h
  cases ρ with
  | nil =>
    rw [entryAt_nil_D3] at h
    obtain ⟨c,ht,slot⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mem,atC⟩ := (slice_row src _ _).mp ht
    exact bound _ n mem
      (by rw [Tree.entryAt];simp only [atC,Option.bind_some];exact slot)
  | cons z ρ =>
    obtain ⟨r,s⟩ := z
    rw [entryAt_cons_D3] at h
    obtain ⟨_,ht,sub⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,slot⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨mem,atC⟩ := (slice_row src _ _).mp hu
    let c : ColAddr := ⟨t.path ++ (t.col+r,s)::ρ,j⟩
    have atX : E.entryAt ⟨c,n⟩ = some x := by
      unfold Tree.colAt at atC
      obtain ⟨⟨cs⟩,w,d⟩ := Option.bind_eq_some_iff.mp atC
      simp only [Tree.entryAt,Tree.colAt,c,Tree.forestAt_append,w,Option.bind_some]
      change (Tree.node cs).entryAt ⟨⟨(t.col+r,s)::ρ,j⟩,n⟩ = some x
      change cs[t.col+r]? = some u at d
      rw [entryAt_cons_D3,d,Option.bind_some,slot,Option.bind_some];exact sub
    obtain ⟨_,hv,_⟩ := Tree.colAt_of_entryAt atX
    have mc := (Tree.mem_colAddrs_iff E c).mpr (by rw [hv];rfl)
    exact bound c n ((inner_iff (a := t) (j := t.col+r) (m := s) (xs := ρ) src rfl mc).mpr
      ((row_iff src).mp mem)) atX

def restore (r b x : Nat) := if x = 0 then r else b + (x-1)

theorem restore_lt {r b : Nat} (l : r < b) (X Y : Forest) :
    X.map (restore r b) < Y.map (restore r b) ↔ X < Y := by
  have mono : StrictMono (restore r b) := by
    intro i j h; unfold restore; split_ifs <;> omega
  have cmp (i j : Nat) : compare (restore r b i) (restore r b j) = compare i j := by
    simp only [Nat.compare_eq_ite_lt,mono.lt_iff_lt]
  rw [Forest.lt_iff_cmp,Forest.lt_iff_cmp,Tree.cmp_map cmp]

theorem map_twice (X : Forest) (f g h : Nat → Nat)
    (v : ∀ e x, X.entryAt e = some x → g (f x.1) = h x.1) :
    (X.map f).map g = X.map h := by
  match X with
  | .node cs =>
    simp only [Tree.map,treeMapCols_eq_map,List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    simp only [Function.comp_apply,treeMapCol_eq_map,List.map_map]
    refine List.map_congr_left fun ⟨p,F⟩ hf => ?_
    obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hf
    have root : g (f p) = h p := v ⟨⟨[],a⟩,b⟩ (p,F) (by rw [entryAt_nil_D3,ha,Option.bind_some,hb])
    have sub : ∀ e x, F.entryAt e = some x → g (f x.1) = h x.1 := by
      rintro ⟨⟨π,j⟩,n⟩ x atX
      exact v ⟨⟨(a,b)::π,j⟩,n⟩ x (by rw [entryAt_cons_D3,ha,Option.bind_some,hb,Option.bind_some];exact atX)
    simp only [Function.comp_apply,root,map_twice F f g h sub]
termination_by sizeOf X
decreasing_by
  have a := List.sizeOf_lt_of_mem hc
  have b := List.sizeOf_lt_of_mem hf
  simp at b ⊢; omega

theorem same (src : InL E) (closed : out E a = none) (step : up E t = some a)
    {b : Nat} (l : t.num 0 ≤ b) :
    (full E t).map (restore (a.num 0) b) = shift (t.num 0) (b-t.num 0) (slice E t) := by
  apply map_twice
  intro e x h
  have s := support_slice src closed step e x h
  unfold restore freeze shiftVal; split_ifs <;> omega

theorem align (src : InL E) (closed : out E a = none) (step : up E t = some a) (d : Nat) :
    (full E t).map (restore (a.num 0+d) (t.num 0+d)) = shift 0 d (slice E t) := by
  apply map_twice
  intro e x h
  have s := support_slice src closed step e x h
  unfold restore freeze shiftVal; split_ifs <;> omega

theorem weak_full (s : IsStd E) (closed : out E a = none) (mt : t ∈ E.colAddrs)
    (mc : c ∈ E.colAddrs) (p : up E t = some a) (q : up E c = some a)
    (path : c.path = t.path) (le : t.col ≤ c.col) : ¬ full E t < full E c := by
  let b := t.num 0 + c.num 0
  have ht : t.num 0 ≤ b := Nat.le_add_right _ _
  have hc : c.num 0 ≤ b := Nat.le_add_left _ _
  rw [← restore_lt ((up_lt p).trans_le ht),same (std_inL s) closed p ht,
    same (std_inL s) closed q hc,← relKey_lt_iff b,R5WSiblings.moved ht,R5WSiblings.moved hc]
  exact (sameParent s mt mc p q path le).not_gt
end
end R5WMixedRows
