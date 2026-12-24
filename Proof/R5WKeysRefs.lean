import R5WKeysPhysical
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WKeys
open R5WInternal R5WCode R5WHistory Encodable Denumerable OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank
open scoped R5WCode
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {a b c : Raw.Func}

def Ref (s t w : N) :=
  (R.left w = R.S R.one ∧ (t < R.right w ∨ ∃ p < t, R.right w = R.S p ∧ Prior R s t t p)) ∨
  (R.left w ≠ R.S R.one ∧ R.right w = R.zero)

def Refs (s t : N) := ∀ i < len R (get R s t),
  let height := expr R (R.right (get R (get R s t) i))
  ∀ j < len R height, Ref R s t (get R height j)

def Profile (x : N) := ∀ k < len R (R5WHistory.index R x),
  let v := get R (R5WHistory.index R x) k
  ∀ t < len R (R.right v), ¬t < R.left v → Refs R (R.right v) t

theorem ref_pr (p : Raw.PR a) (q : Raw.PR b) (r : Raw.PR c) :
    Raw.PRPred (fun A z => Ref A (a A z) (b A z) (c A z)) := by
  have h := r.left.eq Raw.PR.zero.succ.succ
  have x := Raw.PR.id.left
  have y := Raw.PR.id.right
  have u := q.comp x
  have e := (((r.comp x).right.eq y.succ).and (prior_pr (p.comp x) u u y)).exBound q
  refine ((h.and ((q.lt r.right).or e)).or (h.neg.and (r.right.eq Raw.PR.zero))).of_iff ?_
  intro M _ _ V B z
  simp only [Ref,B.left_pair,B.right_pair];rfl

theorem refs_pr : R5WInternal.Reads (fun B => Refs B) := by
  intro _ _ s t
  have z := Raw.PR.id.left
  have y := Raw.PR.id.right
  have l := get_pr s t
  have h := (show Raw.PR expr from compute_pr _ _).comp (get_pr (l.comp z) y).right
  refine (((ref_pr (s.comp z.left) (t.comp z.left) (get_pr (h.comp z) y)).allBound (len_pr h)).allBound (len_pr l)).of_iff ?_
  intro M _ _ V B u
  simp only [Refs,B.left_pair,B.right_pair]

theorem profile_pr : Raw.PRPred (fun B => Profile B) := by
  have z := Raw.PR.id.left
  have y := Raw.PR.id.right
  have v := get_pr (index_pr.comp z) y
  have p := (y.lt (v.comp z).left).neg.imp (refs_pr (v.comp z).right y)
  refine ((p.allBound (len_pr v.right)).allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ V B u
  simp only [Profile,B.left_pair,B.right_pair]

theorem references (F : Forest) (w : Token) (h : w ∈ traverse (enc F)) (p : w.1 = 2) :
    ∃ a e, F.entryAt a = some e ∧ w.2 = e.1 + 1 := by
  rw [traverse_eq,columns,List.mem_flatMap] at h
  obtain ⟨c,hc,k⟩ := h
  obtain ⟨c,q,rfl⟩ := List.mem_map.mp hc
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp q
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at k
  rcases k with (rfl|k)|rfl
  · contradiction
  · obtain ⟨a,ha,l⟩ := List.mem_flatMap.mp k
    rw [entries] at ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at l
    rcases l with rfl|l|rfl
    · refine ⟨⟨⟨[],j⟩,i⟩,e,?_,rfl⟩
      cases F;rw [Tree.cols] at hj
      rw [entryAt_nil_D3,hj];exact hi
    · obtain ⟨⟨⟨π,t⟩,n⟩,r,u,g⟩ := references e.2 _ l p
      refine ⟨⟨⟨(j,i)::π,t⟩,n⟩,r,?_,g⟩
      cases F;rw [Tree.cols] at hj
      rw [entryAt_cons_D3,hj,Option.bind_some,hi];exact u
    contradiction
  contradiction
termination_by sizeOf F
decreasing_by
  have x := List.sizeOf_lt_of_mem q
  have y := List.sizeOf_lt_of_mem he
  cases e;cases F;simp [Tree.cols] at x y ⊢;omega
end
end R5WKeys
