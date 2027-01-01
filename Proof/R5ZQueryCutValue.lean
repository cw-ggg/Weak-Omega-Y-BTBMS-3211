import R5ZQueryCutPair
/-! 任意标准输入只检查实际出现的固定点叶。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries
variable {α β : Type} {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S S' : α → Prop} {T T' : β → Prop} {read : List α → α} {load : List β → β}
variable {C : Codec α} {D : Codec β}

def Restricted (q : Queries α) (C : Codec α) (S' : α → Prop) (x : α) : Prop :=
  ∀ z ∈ leaves (C.read x).term, ∀ d ∈ q.blocks z, S' d

section
variable [LinearOrder α] (a : q.Alphabet N S read) (s : SupplyCut S S') (c : C.Correct N)
include a s c

theorem restricted_iff (x : N.point) : Restricted q C S' (N.raw x) ↔
    ∀ z, Fixed N z → N.score z ≤ N.rank x → ∀ d ∈ q.blocks z, S' d := by
  obtain ⟨n,e⟩ := c.read x
  constructor
  · intro h z f l
    obtain ⟨w,p,i⟩ := n.find f (l.trans_eq e.symm)
    have j := first_mem p
    exact s.below_eq a (supported n _ j).1 (h w j) f i
  · intro h z m
    obtain ⟨f,l⟩ := supported n z m
    exact h z f (l.trans_eq e)

theorem Restricted.below {x y : N.point} (h : Restricted q C S' (N.raw x))
    (l : N.rank y ≤ N.rank x) : Restricted q C S' (N.raw y) :=
  (restricted_iff a s c y).mpr (fun z f i => (restricted_iff a s c x).mp h z f (i.trans l))

theorem Restricted.lt_of_missing {x : N.point} (h : Restricted q C S' (N.raw x))
    {z d : α} (f : Fixed N z) (m : d ∈ q.blocks z) (v : ¬ S' d) : N.rank x < N.score z :=
  lt_of_not_ge (fun i => v ((restricted_iff a s c x).mp h z f i d m))
end

theorem score_across {a : Form α} {b : Form β}
    (h : Across (fun x y => N.score x = M.score y) a b) : val N.score a = val M.score b := by
  induction h with
  | empty => rfl
  | entry e => exact e
  | join _ _ u v => rw [val_more,val_more,u,v]

theorem Restricted.move (c : C.Correct N) (d : D.Correct M)
    {f : α → Option β} {k : β → Option α} (x : N.point) (h : Restricted q C S' (N.raw x))
    (step : ∀ z, Fixed N z → (∀ a ∈ q.blocks z, S' a) →
      ∃ w, f z = some w ∧ (∀ b ∈ r.blocks w, T' b) ∧ N.score z = M.score w ∧ k w = some z) :
    ∃ y : M.point, C.move D f (N.raw x) = some (M.raw y) ∧
      Restricted r D T' (M.raw y) ∧ N.rank x = M.rank y ∧ D.move C k (M.raw y) = some (N.raw x) := by
  obtain ⟨n,e⟩ := c.read x
  have fromLeaf := fun z m => step z (supported n z m).1 (h z m)
  obtain ⟨u,l⟩ := (accepts (s:=C.read (N.raw x)) (f:=f)).mpr (by
    intro z m
    obtain ⟨w,i,_⟩ := fromLeaf z m
    exact ⟨w,i⟩)
  have graph := (Across.change l).refineGraph (F:=fun z w =>
      (∀ b ∈ r.blocks w, T' b) ∧ N.score z = M.score w ∧ k w = some z) (by
    intro z m w i
    obtain ⟨w',i',v⟩ := fromLeaf z m
    rw [Option.some.inj (i.symm.trans i')]
    exact v)
  have rank := graph.sub (F:=fun z w => N.score z = M.score w) (fun _ _ v => v.2.1)
  have inc : Increasing N.score M.score (fun z w => N.score z = M.score w) := by
    constructor
    · intro i j eq h'
      rw [← eq]
      exact h'
    · intro i j a b eq eq'
      rw [eq,eq']
  have normal := rank.lawful inc n
  obtain ⟨y,i,v⟩ := d.write u normal
  have same : (D.read (M.raw y)).term = u.term := by rw [← i,d.fixed_write normal]
  refine ⟨y,Option.map_eq_some_iff.mpr ⟨_,l,i⟩,?_,e.symm.trans ((score_across rank).trans v.symm),?_⟩
  · intro w m
    rw [same] at m
    obtain ⟨_,_,j⟩ := graph.reverse.each m
    exact j.1
  · apply c.apply_move
    rw [same]
    exact graph.reverse.sub (fun _ _ v => v.2.2)

namespace Pair
variable [LinearOrder α] [LinearOrder β] {g : BlockMap α β} {j : BlockMap β α}
variable (a : q.Alphabet N S read) (b : r.Alphabet M T load)
  (s : SupplyCut S S') (t : SupplyCut T T') (p : Pair q N S' r M T' g j)
  (c : C.Correct N) (d : D.Correct M)
include a b s t p c d

theorem cut_left (x : N.point) (h : Restricted q C S' (N.raw x)) :
    ∃ y : M.point, q.value C D g load (N.raw x) = some (M.raw y) ∧
      Restricted r D T' (M.raw y) ∧ N.rank x = M.rank y ∧
      r.value D C j read (M.raw y) = some (N.raw x) := by
  refine h.move c d (f:=q.convert g load) (k:=r.convert j read) x ?_
  intro z v u
  obtain ⟨w,e,_,out⟩ := p.cut_forward a b s t v u
  exact ⟨w,e,out⟩

theorem cut_right (y : M.point) (h : Restricted r D T' (M.raw y)) :
    ∃ x : N.point, r.value D C j read (M.raw y) = some (N.raw x) ∧
      Restricted q C S' (N.raw x) ∧ N.rank x = M.rank y ∧
      q.value C D g load (N.raw x) = some (M.raw y) := by
  have step := fun z v u => p.cut_backward a b s t (y:=z) v u
  obtain ⟨x,e,v,i,o⟩ := h.move d c (f:=r.convert j read) (k:=q.convert g load)
      (r:=q) (T':=S') y (by
    intro z f u
    obtain ⟨w,l,_,n,eq,back⟩ := step z f u
    exact ⟨w,l,n,eq.symm,back⟩)
  exact ⟨x,e,v,i.symm,o⟩
end Pair
end R5Z.Cantor.Queries
