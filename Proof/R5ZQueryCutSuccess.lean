import R5ZQueryCut
/-! 只在当前秩以下使用归纳假设。安装新词前先与已译支撑比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.BlockLaw
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S S' : α → Prop} {T T' : β → Prop} {read : List α → α} {load : List β → β}
variable {g : BlockMap α β} {x : α} {f : α → Option β}
variable (a : q.Alphabet N S read) (b : r.Alphabet M T load)
  (s : SupplyCut S S') (t : SupplyCut T T') (z : q.BlockLaw N S' r M T' g)
include a z

theorem cut_make (v : Earlier N M f x) (h : Fixed N x) (c : ∀ d ∈ q.blocks x, S' d) :
    ∃ bs, q.prepare g f x = some bs ∧ bs ≠ [] ∧ (∀ b ∈ bs, T' b) ∧
      bs.Pairwise (fun d e => e ≤ d) ∧ ∀ y ∈ bs.flatMap r.support, ∃ t ∈ q.calls x, f t = some y := by
  obtain ⟨n,_,p,_⟩ := a.valid h
  have atd := fun d (m : d ∈ q.blocks x) => z.valid _ (c _ m) _ (v.on (support_below a.step h le_rfl m))
  obtain ⟨bs,l⟩ := (Table.map_all (f:=q.applyBlock g f) (xs:=q.blocks x)).mpr (by
    intro d k;obtain ⟨b,e,_⟩ := atd d k;exact ⟨b,e⟩)
  have e := Table.map_iff.mp l
  refine ⟨bs,l,?_,?_,?_,?_⟩
  · intro t
    have i := List.Forall₂.length_eq e
    exact n (List.length_eq_zero_iff.mp (i.trans (by rw [t];rfl)))
  · intro b m
    obtain ⟨d,j,s⟩ := Table.memberRight e m
    obtain ⟨y,r,i,_⟩ := atd d j
    rw [Option.some.inj (s.symm.trans r)];exact i
  · apply mapped_desc p l
    intro d m y b t
    apply z.lt _ _ (c _ m) (c _ b) t
    exact v.on (List.forall_mem_append.mpr ⟨support_below a.step h le_rfl m,support_below a.step h le_rfl b⟩)
  · intro y m
    obtain ⟨b,i,k⟩ := List.mem_flatMap.mp m
    obtain ⟨d,j,s⟩ := Table.memberRight e i
    obtain ⟨w,r,_,p⟩ := atd d j
    rw [Option.some.inj (s.symm.trans r)] at k
    obtain ⟨t,o,g⟩ := p y k
    exact ⟨_,List.mem_flatMap.mpr ⟨_,j,o⟩,g⟩

include b s t

theorem cut_extend (h : Fixed N x) (cut : ∀ d ∈ q.blocks x, S' d)
    (ih : ∀ y, N.score y < N.score x → Fixed N y → Result q N r M g f y)
    (eq : f x = (q.prepare g f x).map load) :
    Result q N r M g f x ∧ ∀ w, f x = some w → ∀ e ∈ r.blocks w, T' e := by
  have v := earlier ih
  obtain ⟨bs,prep,n,c,p,k⟩ := z.cut_make a v h cut
  have l : ∀ y, Fixed N y → N.score y < N.score x →
      ∃ s, f y = some s ∧ Fixed M s ∧ r.blocks s < bs := by
    intro y u i
    obtain ⟨yy,e,j,m⟩ := (ih _ i u).done
    refine ⟨yy,e,j,strict_list ((a.lt _ _ u h).mp i) m prep ?_⟩
    intro d v' e' w' lt
    apply z.lt _ _ (s.below a h cut u i _ v') (cut _ w') lt
    exact v.on (List.forall_mem_append.mpr ⟨support_below a.step u i.le v',
      support_below a.step h le_rfl w'⟩)
  have ready : r.ValidBlocks T bs := by
    refine ⟨n,fun _ i => t.sub _ (c _ i),p,?_⟩
    intro w m
    obtain ⟨y,u,i⟩ := k w m
    obtain ⟨j,o,_⟩ := a.step.descend h u
    obtain ⟨s,e,_,m⟩ := l y j o
    rw [Option.some.inj (i.symm.trans e)];exact m
  obtain ⟨w,j⟩ := b.install ready
  have out : f x = some (load bs) := by rw [eq,prep];rfl
  refine ⟨⟨⟨_,out,w,by rw [j];exact prep⟩,?_⟩,?_⟩
  case refine_2 =>
    intro y l
    rw [Option.some.inj (l.symm.trans out),j]
    exact c
  intro y u i s r' o m
  obtain ⟨d,e,g',a'⟩ := l y u i
  rw [Option.some.inj (o.symm.trans e),Option.some.inj (m.symm.trans out)]
  exact (b.lt _ _ g' w).mpr (by rw [j];exact a')

theorem cut_success (h : Fixed N x) (cut : ∀ d ∈ q.blocks x, S' d) :
    Result q N r M g (q.convert g load) x ∧
      ∀ w, q.convert g load x = some w → ∀ e ∈ r.blocks w, T' e := by
  induction x using (InvImage.wf N.score wellFounded_lt).induction with
  | h x ih =>
    exact z.cut_extend a b s t h cut (fun y l v => (ih y l v (s.below a h cut v l)).1)
      (a.step.equation g load h)

end R5Z.Cantor.Queries.BlockLaw
