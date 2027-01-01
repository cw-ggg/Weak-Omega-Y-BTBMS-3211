import R5ZBTFirstCursor
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

def Ready (r : ℕ) (T : Forest) (c : ColAddr) (k : ℕ) := c ∈ T.colAddrs ∧ 0 < c.num 0 ∧
  k ≤ (parents T c).length ∧ Fresh r (LL ((R5Z.Phys.raw T c).take k))

theorem ready (h : Last r T) (m : c ∈ T.colAddrs) (v : 0 < c.num 0)
    (l : k ≤ (parents T c).length) (t : k < (parents T c).length ∨ follow T c ≠ []) : Ready r T c k := by
  refine ⟨m,v,l,?_⟩
  have f := h.atCol m
  rcases t with n|n
  · rw [parents,List.length_map] at n;exact prior_fresh f.left n
  by_cases e : R5Z.Phys.raw T c = []
  · rw [e,List.take_nil];exact fun _ u => (List.not_mem_nil u).elim
  rw [LC_eq e] at f
  have g := f _ _ rfl (labels_ne.mpr n)
  intro p u;apply g;rw [← List.take_append_drop k (R5Z.Phys.raw T c),LL_app];exact List.mem_append_left _ u

variable (s : Slice E T r) (a0 : Ready r T c k)
include s a0

theorem position : loc r c ∈ E.colAddrs ∧ k ≤ (parents E (loc r c)).length := by
  rw [Tree.mem_colAddrs_iff,parents,s.col a0.1 a0.2.1]
  exact ⟨(Tree.mem_colAddrs_iff _ _).mp a0.1,a0.2.2.1⟩

theorem due : query E (loc r c) k = raisedQ r (query (sub r T) c k) := by
  rw [query,query,cutQuery,cutQuery,row,row,loc_num,sub_raw]
  have e : R5Z.Phys.raw E (loc r c) = R5Z.Phys.raw T c := by rw [R5Z.Phys.raw,R5Z.Phys.raw,s.col a0.1 a0.2.1]
  have g := front a0.2.2.2 (c.num 0)
  rw [renew,ks,ks,← List.map_take] at g
  rw [e,g,nu_map (kappa_strictMono _ _ _)]

theorem beginning : cutStart E (loc r c) k = cutStart (sub r T) c k + r := by
  rw [cutStart,cutStart,sub_parents,parents,s.col a0.1 a0.2.1]
  split
  · rw [loc_num];have := a0.2.1;omega
  next n =>
    have y := a0.2.2.1
    rw [parents,List.length_map] at y
    have v : k-1 < (R5Z.Phys.raw T c).length := by unfold R5Z.Phys.raw;omega
    have w := List.getElem?_eq_getElem v
    obtain ⟨p,F,g⟩ : ∃ p F, (R5Z.Phys.raw T c)[k-1]? = some (p,F) := ⟨_,_,w⟩
    have u : ((R5Z.Phys.raw T c).take k)[k-1]? = some (p,F) := by rw [List.getElem?_take,if_pos (by omega),g]
    have l := (clean_slot a0.2.2.2 (List.mem_of_getElem? u)).1
    rw [← R5Z.Phys.raw,parents,← R5Z.Phys.raw,List.getElem?_map,List.getElem?_map,List.getElem?_map,g]
    exact (Nat.sub_add_cancel l).symm

abbrev idx (E : Forest) (c o : ColAddr) (k : ℕ) := pos (row E o) (query E c k)

theorem source (v : 0 < p) (b : c.resolve 0 p = some o) (f : Along E (loc r c) k (p+r)) :
    idx E (loc r c) (loc r o) k = idx (sub r T) c o k ∧
    ∀ u, (parents T o)[idx E (loc r c) (loc r o) k]? = some u → r ≤ u := by
  have mo := mem_colAddrs_of_onStack a0.1 ((ColAddr.resolve_spec _ _ _ _).mp b).1
  have e : R5Z.Phys.raw E (loc r o) = R5Z.Phys.raw T o := by
    rw [R5Z.Phys.raw,R5Z.Phys.raw,s.col mo ((ColAddr.resolve_num b).symm ▸ v)]
  have h := s.last.atCol mo
  let j := idx E (loc r c) (loc r o) k
  have y : Fresh r (LL ((R5Z.Phys.raw T o).take j)) ∧ ∀ u, (parents T o)[j]? = some u → r ≤ u := by
    by_cases g : follow T o = []
    · obtain ⟨i,t,G,con,w,ne⟩ := owner a0.1 ((ColAddr.resolve_spec _ _ _ _).mp b).1 g
      have z : (loc r o).container (loc r c) = some ⟨loc r o,i⟩ := by rw [loc,container_underCol,con];rfl
      have l : j ≤ i := below s.legal (position s a0).1 (position s a0).2 f (lifted_res r b) z
      have n := (List.getElem?_eq_some_iff.mp w).1
      refine ⟨prior_fresh h.left (by omega),?_⟩
      intro u m
      rw [parents,← R5Z.Phys.raw,List.getElem?_map] at m
      obtain ⟨⟨p,H⟩,a,rfl⟩ := Option.map_eq_some_iff.mp m
      rcases l.eq_or_lt with l|l
      · rw [l] at a;obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans w))
        exact le_of_not_gt (fun bad => ne (no_body h.left (List.mem_of_getElem? w) bad))
      exact (clean_slot (prior_fresh h.left n) (List.mem_of_getElem? (by rw [List.getElem?_take,if_pos l,a]))).1
    have clean : Fresh r (LL (R5Z.Phys.raw T o)) := by
      by_cases m : R5Z.Phys.raw T o = []
      · rw [m];exact fun _ u => (List.not_mem_nil u).elim
      rw [← LC_eq m];exact h _ _ rfl (labels_ne.mpr g)
    constructor
    · intro u m;apply clean;rw [← List.take_append_drop j (R5Z.Phys.raw T o),LL_app];exact List.mem_append_left _ m
    intro u m;rw [parents,← R5Z.Phys.raw,List.getElem?_map] at m
    obtain ⟨⟨p,H⟩,a,rfl⟩ := Option.map_eq_some_iff.mp m
    exact (clean_slot clean (List.mem_of_getElem? a)).1
  refine ⟨?_,y.2⟩
  have cl := y.1;unfold j idx pos row at cl
  rw [e,loc_num] at cl
  have eq := keep (i:=o.num 0) h.left (cutQuery_noninc _ _) cl
  rw [renew,← query,kr,due s a0,raisedQ,cursor_map (kappa_strictMono _ _ _)] at eq
  rw [idx,idx,pos,pos,row,row,e,loc_num,sub_raw];rw [due s a0];exact eq
end R5ZBTFirst
