import R5ZCantorQueryCompare
/-! Recursion over actual source ranks. The new word is only decoded after comparison
    with all earlier words. See OUTER_RECURSION §4. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S : α → Prop} {T : β → Prop} {read : List α → α} {load : List β → β}
variable {f : α → Option β} {g : BlockMap α β} {x y : α}

structure Result (q : Queries α) (N : Names α) (r : Queries β) (M : Names β)
    (g : BlockMap α β) (f : α → Option β) (x : α) : Prop where
  done : ∃ b, f x = some b ∧ Fixed M b ∧ q.prepare g f x = some (r.blocks b)
  strict : ∀ y, Fixed N y → N.score y < N.score x →
    ∀ a b, f y = some a → f x = some b → M.score a < M.score b

omit [LinearOrder α] [LinearOrder β] in
theorem earlier (ih : ∀ y, N.score y < N.score x → Fixed N y → Result q N r M g f y) :
    Earlier N M f x := by
  constructor
  · intro y h k
    obtain ⟨z,t,u,_⟩ := (ih _ k h).done
    exact ⟨z,t,u⟩
  exact fun y z u v l m => (ih _ m v).strict _ u l

namespace BlockLaw
variable (a : q.Alphabet N S read) (b : r.Alphabet M T load) (z : q.BlockLaw N S r M T g)
include a b z

theorem extend (h : Fixed N x)
    (ih : ∀ y, N.score y < N.score x → Fixed N y → Result q N r M g f y)
    (eq : f x = (q.prepare g f x).map load) : Result q N r M g f x := by
  have v := earlier ih
  obtain ⟨bs,t,n,c,p,k⟩ := z.make a v h
  have l : ∀ y, Fixed N y → N.score y < N.score x →
      ∃ s, f y = some s ∧ Fixed M s ∧ r.blocks s < bs := by
    intro y u i
    obtain ⟨s,e,j,m⟩ := (ih _ i u).done
    exact ⟨s,e,j,z.compare a f v u h i le_rfl m t⟩
  have ready : r.ValidBlocks T bs := by
    refine ⟨n,c,p,?_⟩
    intro w m
    obtain ⟨y,u,i⟩ := k w m
    obtain ⟨j,o,_⟩ := a.step.descend h u
    obtain ⟨s,e,_,m⟩ := l y j o
    rw [Option.some.inj (i.symm.trans e)];exact m
  obtain ⟨w,j⟩ := b.install ready
  have out : f x = some (load bs) := by rw [eq,t];rfl
  refine ⟨⟨_,out,w,by rw [j];exact t⟩,?_⟩
  intro y u i s r' o m
  obtain ⟨d,e,g',a'⟩ := l y u i
  rw [Option.some.inj (o.symm.trans e),Option.some.inj (m.symm.trans out)]
  exact (b.lt _ _ g' w).mpr (by rw [j];exact a')

theorem success (h : Fixed N x) : Result q N r M g (q.convert g load) x := by
  induction x using (InvImage.wf N.score wellFounded_lt).induction with
  | h x ih => exact z.extend a b h ih (a.step.equation g load h)

theorem on_table (p : List α) (k : ∀ y ∈ p, Fixed N y) : On N M (q.convert g load) p := by
  constructor
  · intro y m
    obtain ⟨s,t,u,_⟩ := (z.success a b (k _ m)).done
    exact ⟨k _ m,s,t,u⟩
  exact fun _ l _ v => (z.success a b (k _ v)).strict _ (k _ l)
end BlockLaw
end R5Z.Cantor.Queries
