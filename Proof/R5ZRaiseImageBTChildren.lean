import R5ZRaiseImageBTCandidate
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}
open R5ZTreeBT (head packet)

theorem Candidate.clean (v : Candidate b w d) : R5ZTreeBT.CleanHead d := by
  obtain ⟨cs,g⟩ := v.block.start
  have a := v.bare_free;have c := v.pair_free
  rw [g,List.tail_cons] at a c
  refine ⟨v.block,?_⟩;rw [g];intro x m
  rcases List.mem_cons.mp m with rfl|m
  · decide
  exact decide_eq_true ⟨fun e => a (e ▸ m),fun e => c (e ▸ m)⟩

theorem Candidate.unique (v : Candidate b w d) (t : Candidate b w e) : d = e := by
  have a := (compare_all (R:=Charged b) (price_order (by
    rw [← v.actual];exact (batch_of_solid v.solid).run.1)) v.aligned start_link t.aligned).eq.mpr rfl
  have eq := List.map_injective_iff.mpr R5Z.Phys.tokens_inj a
  obtain ⟨cs,g⟩ := v.block.start;obtain ⟨ds,h⟩ := t.block.start
  rw [g,h,List.tail_cons,List.tail_cons] at eq;subst ds
  exact (R5ZPaste.node_cols _).symm.trans ((congrArg Tree.node (g.trans h.symm)).trans (R5ZPaste.node_cols _))

theorem Candidate.high_iff (v : Candidate b w d) :
    (∀ h ∈ b.high, h < d) ↔ ∀ l ∈ (lifted d).2, ∀ e ∈ l.kids, e < d := by
  have g := (Named.covers forest_ready (batch_of_solid v.solid).ok.toInput).high
  have k : b = Named.books forests (cost (lifted d).2) ((lifted d).2.map packet) := v.actual.symm
  rw [k]
  constructor
  · intro lt l m e i
    have p := (v.solid _ m).1
    have h := p.2.2 _ i
    have u : head e < d := lt _ ((g _).mpr (List.mem_flatMap.mpr
      ⟨_,List.mem_map_of_mem m,p.form.mem (by rw [p.data.back];exact i)⟩))
    have r := R5ZTreeBT.data h
    have t := R5ZTreeBT.head_lt r.clean v.clean r.shape.blocks
      (R5ZTreeBT.Shape.tail (v:=Tree.empty) (.inl rfl)).blocks u
    rw [r.single] at t
    have eq : R5ZTreeBT.join d (R5ZTreeBT.unpack R5ZTreeBT.nilT) = d := by
      change Tree.node (d.cols ++ []) = d;rw [List.append_nil,R5ZPaste.node_cols]
    rw [eq] at t;exact t
  intro lt h m
  obtain ⟨_,j,i⟩ := List.mem_flatMap.mp ((g _).mp m)
  obtain ⟨l,k,rfl⟩ := List.mem_map.mp j
  obtain ⟨e,r,le⟩ := (v.solid _ k).1.data.bound h i
  exact (le.trans (R5ZRaisedBT.head_le e)).trans_lt (lt _ k _ r)
end R5ZRaiseImageBT
