import R5ZThinSplit
import R5ZCheckOuter

/-! 逐个 2 切开，计入首个 2，补回共同的 1。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open Letter (Relative)
open R5ZCheck.Outer (divided chunks)
variable {s t u : Expr} {ps : List Expr}

abbrev bodies (ps : List Expr) := ps.flatMap (fun x => x.val.tail)

structure Blocks (t : Expr) (ps : List Expr) : Prop where
  each : ∀ x ∈ ps, Block x
  word : t.val = 1 :: bodies ps

theorem Blocks.make (h : ∀ x ∈ ps, Block x) : ∃ t : Expr, Blocks t ps ∧ Shape t := by
  obtain ⟨t,a,k⟩ := shape_of_list (w:=bodies ps) (by
    intro i m;obtain ⟨x,y,z⟩ := List.mem_flatMap.mp m;exact Shape.min (.inr (h x y).toThin) z) (by
    cases ps with
    | nil => exact .inl rfl
    | cons p ps =>
      obtain ⟨w,v⟩ := (h p List.mem_cons_self).start
      exact .inr ⟨w ++ bodies ps,by unfold bodies;rw [List.flatMap_cons,v];rfl⟩)
  exact ⟨t,⟨h,a⟩,k⟩

theorem Blocks.shape (v : Blocks t ps) : Shape t := by
  obtain ⟨u,h,k⟩ := Blocks.make v.each
  rwa [show t = u from Subtype.ext (v.word.trans h.word.symm)]

theorem Blocks.cons (v : Blocks t (s::ps)) : Block s ∧ ∃ u, Blocks u ps ∧ t.val = join s u 0 := by
  have h := v.each s List.mem_cons_self
  obtain ⟨u,m,_⟩ := Blocks.make (ps:=ps) (fun x k => v.each x (List.mem_cons_of_mem _ k))
  obtain ⟨l,y⟩ := h.start
  exact ⟨h,u,m,by rw [v.word,join,m.word];simp [bodies,y]⟩

theorem blocks_exists (z : Shape t) : ∃ ps, Blocks t ps := by
  induction t using WellFounded.induction (measure len).wf with
  | h t ih =>
    rcases z with z|z
    · exact ⟨[],by exact ⟨by simp,z⟩⟩
    obtain ⟨s,u,p,a,w,k⟩ := split_two z
    obtain ⟨ps,v⟩ := ih u k a
    obtain ⟨l,y⟩ := p.start
    refine ⟨s::ps,?_,?_⟩
    · intro x m;rcases List.mem_cons.mp m with rfl|m
      · exact p
      exact v.each x m
    rw [w,join,v.word];simp [bodies,y]

theorem Blocks.chunks_eq (v : Blocks t ps) : chunks 2 t.val = ps.map (fun x => x.val.tail) := by
  induction ps generalizing t with
  | nil => rw [v.word];rfl
  | cons s ps ih =>
    obtain ⟨h,u,z,w⟩ := v.cons
    obtain ⟨l,y⟩ := h.start
    have k := h.single;rw [y] at k
    obtain ⟨a,b⟩ := z.shape.start
    have m : a = [] ∨ ∃ l, a = 2 :: l := by
      rcases z.shape with p|p
      · exact .inl (List.cons.inj (b.symm.trans p)).2
      obtain ⟨_,f⟩ := p.start;exact .inr ⟨_,(List.cons.inj (b.symm.trans f)).2⟩
    have r := ih z;rw [b] at r
    rw [w,join,b,y,List.tail_cons,List.map_cons,y,List.tail_cons]
    rw [show a.map (· + 0) = a from List.map_id _]
    change chunks 2 ((2::l) ++ a) = _
    rw [divided _ (show 2 ∉ l from k) m,← r];rfl

theorem Blocks.expo_eq (v : Blocks t ps) : expo t = (ps.map expo).sum := by
  induction ps generalizing t with
  | nil => exact Shape.one v.word
  | cons s ps ih =>
    obtain ⟨h,u,z,w⟩ := v.cons
    rw [join_add h.toThin z.shape w,ih z,List.map_cons,List.sum_cons]

theorem Blocks.rank_eq (v : Blocks t ps) : rank t = Ordinal.omega0 ^ (ps.map expo).sum := by
  rw [v.shape.power,v.expo_eq]
end R5Z.Thin
