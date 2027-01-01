import R5ZQueryCutSuccess
/-! 单向恢复加两侧秩不减，给出两个初段之间双向的保秩互逆。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S S' : α → Prop} {T T' : β → Prop} {read : List α → α} {load : List β → β}
variable {g : BlockMap α β} {j : BlockMap β α} {x : α} {y : β}
variable (a : q.Alphabet N S read) (b : r.Alphabet M T load)
  (s : SupplyCut S S') (t : SupplyCut T T')
include a b s t

namespace BlockLaw
variable (z : q.BlockLaw N S' r M T' g)
include z

theorem cut_back (back : Retract q N S' r M g j) (h : Fixed N x)
    (u : ∀ d ∈ q.blocks x, S' d) :
    ∀ y, q.convert g load x = some y → r.convert j read y = some x := by
  revert u
  refine a.step.induct (P:=fun w => (∀ d ∈ q.blocks w, S' d) → ∀ v,
    q.convert g load w = some v → r.convert j read v = some w) ?_ h
  intro w v ih cut c e
  obtain ⟨w',k,l,p⟩ := (z.cut_success a b s t v cut).1.done
  obtain rfl := Option.some.inj (e.symm.trans k)
  have onEarlier : Earlier N M (q.convert g load) w :=
    earlier (g:=g) (r:=r) (q:=q) (fun _ i o => (z.cut_success a b s t o (s.below a v cut o i)).1)
  have rev : r.prepare j (r.convert j read) c = some (q.blocks w) := by
    refine Table.reverse_map p ?_
    intro d m b' o
    apply back _ (cut _ m) _ (onEarlier.on (support_below a.step v le_rfl m)) _ o
    intro y n
    have i : y ∈ q.calls w := List.mem_flatMap.mpr ⟨_,m,n⟩
    exact ih y i (s.calls a v cut i)
  rw [b.step.equation j read l,rev,Option.map_some,a.back w v]

theorem cut_dominates (h : Fixed N x) (u : ∀ d ∈ q.blocks x, S' d) :
    ∀ w, q.convert g load x = some w → N.score x ≤ M.score w := by
  induction x using (InvImage.wf N.score wellFounded_lt).induction with
  | h x ih =>
    intro w e
    have res := (z.cut_success a b s t h u).1
    obtain ⟨w',k,l,_⟩ := res.done
    obtain rfl := Option.some.inj (e.symm.trans k)
    apply le_of_not_gt
    intro lt
    obtain ⟨p,rfl,_⟩ := N.fixed h
    obtain ⟨v,i⟩ := N.initial p (M.score w) (lt.le.trans (N.read p).le)
    have val := (N.read v).trans i
    have hv : Fixed N (N.raw v) := by rw [Fixed,val];exact l
    have d := val.trans_lt lt
    have cut := s.below a h u hv d
    obtain ⟨y,o,_⟩ := (z.cut_success a b s t hv cut).1.done
    have le := res.strict _ hv d _ _ o e
    exact (ih _ d hv cut y o).not_gt (le.trans_eq val.symm)
end BlockLaw

namespace Pair
variable (p : Pair q N S' r M T' g j)
include p

theorem cut_forward (h : Fixed N x) (u : ∀ d ∈ q.blocks x, S' d) :
    ∃ y, q.convert g load x = some y ∧ Fixed M y ∧ (∀ e ∈ r.blocks y, T' e) ∧
      N.score x = M.score y ∧ r.convert j read y = some x := by
  obtain ⟨res,out⟩ := p.left.cut_success a b s t h u
  obtain ⟨y,e,l,_⟩ := res.done
  have rev := p.left.cut_back a b s t p.recover h u y e
  have rank := le_antisymm (p.left.cut_dominates a b s t h u _ e)
    (p.right.cut_dominates b a t s l (out _ e) _ rev)
  exact ⟨y,e,l,out _ e,rank,rev⟩

theorem cut_backward (h : Fixed M y) (u : ∀ e ∈ r.blocks y, T' e) :
    ∃ x, r.convert j read y = some x ∧ Fixed N x ∧ (∀ d ∈ q.blocks x, S' d) ∧
      N.score x = M.score y ∧ q.convert g load x = some y := by
  obtain ⟨res,out⟩ := p.right.cut_success b a t s h u
  obtain ⟨x,e,k,_⟩ := res.done
  obtain ⟨v,rfl,_⟩ := N.fixed k
  have le := p.right.cut_dominates b a t s h u _ e
  obtain ⟨w,i⟩ := N.initial v _ (le.trans (N.read v).le)
  have val := (N.read w).trans i
  have fixed : Fixed N (N.raw w) := by rw [Fixed,val];exact h
  have cut := s.below_eq a k (out _ e) fixed (val.le.trans le)
  obtain ⟨c,o,_,_,l,f⟩ := p.cut_forward a b s t fixed cut
  obtain rfl := M.identify _ _ h (val.symm.trans l)
  exact ⟨_,f,fixed,cut,val,o⟩
end Pair
end R5Z.Cantor.Queries
