import R5ZCantorQueryLocal
/-! Compare before asking for strict support of the newly written list. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S : α → Prop} {T : β → Prop} {read : List α → α} {load : List β → β}
variable {f : α → Option β} {ds es : List α} {g : BlockMap α β} {x y u d e : α}
variable {bs cs : List β}

theorem mapped_desc {k : α → Option β} (v : ds.Pairwise (fun d e => e ≤ d))
    (m : ds.mapM k = some bs)
    (l : ∀ d ∈ ds, ∀ e ∈ ds, d < e → ∀ x y, k d = some x → k e = some y → x < y) :
    bs.Pairwise (fun d e => e ≤ d) := by
  have a := Table.map_iff.mp m
  clear m
  unfold Table.Parallel at a
  induction a with
  | nil => exact .nil
  | @cons d b ds bs k' p ih =>
    obtain ⟨q,h⟩ := List.pairwise_cons.mp v
    refine List.pairwise_cons.mpr ⟨?_,ih h (fun _ g _ j => l _ (.tail _ g) _ (.tail _ j))⟩
    intro y m
    obtain ⟨e,i,j⟩ := Table.memberRight p m
    rcases (q e i).eq_or_lt with rfl|t
    · exact (Option.some.inj (j.symm.trans k')).le
    exact (l e (.tail _ i) d List.mem_cons_self t _ _ j k').le

namespace BlockLaw
variable (a : q.Alphabet N S read) (z : q.BlockLaw N S r M T g)
include a z

theorem compare (f : α → Option β) (v : Earlier N M f u) (i : Fixed N x) (j : Fixed N y)
    (h : N.score x < N.score y) (k : N.score y ≤ N.score u)
    (l : q.prepare g f x = some bs) (m : q.prepare g f y = some cs) : bs < cs := by
  apply strict_list ((a.lt _ _ i j).mp h) l m
  intro d p e b t
  apply z.lt d e ((a.valid i).2.1 _ p) ((a.valid j).2.1 _ b) t
  exact v.on (List.forall_mem_append.mpr ⟨support_below a.step i (h.le.trans k) p,support_below a.step j k b⟩)

theorem make (v : Earlier N M f x) (h : Fixed N x) :
    ∃ bs, q.prepare g f x = some bs ∧ bs ≠ [] ∧ (∀ b ∈ bs, T b) ∧
      bs.Pairwise (fun d e => e ≤ d) ∧ ∀ y ∈ bs.flatMap r.support, ∃ t ∈ q.calls x, f t = some y := by
  obtain ⟨n,c,p,_⟩ := a.valid h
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
end BlockLaw
end R5Z.Cantor.Queries
