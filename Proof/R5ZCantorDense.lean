import R5ZCantorTrace
/-! The boundary used for the high labels is the number of distinct old leaves across all layers. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {H α : Type} [LinearOrder H] [LinearOrder α]
variable {C : Codec α} {N : Names α} {w : Books H α} {n : ℕ}
variable {ts : List (Named H α)} {us : List Layer}

structure Indexed (C : Codec α) (N : Names α) (w : Books H α)
    (ts : List (Named H α)) (us : List Layer) : Prop extends Covers N C ts w where
  native : Codec.Native N (ts.flatMap values)
  paired : List.Forall₂ (Assigned C w) ts us

def indexAll (C : Codec α) (n : ℕ) (ts : List (Named H α)) :=
  ts.mapM (assign C (books C n ts) n)

theorem indexed (p : C.Ready N) (b : Input N n ts) :
    ∃ us, indexAll C n ts = some us ∧ Indexed C N (books C n ts) ts us := by
  have v := covers p b
  have e : ∃ us, indexAll C n ts = some us := by
    apply Table.map_all.mpr
    intro t m
    obtain ⟨a,k⟩ := v.complete (t:=t) (fun _ l => List.mem_flatMap.mpr ⟨_,m,l⟩)
      (fun _ l => List.mem_flatMap.mpr ⟨_,m,l⟩)
    exact ⟨_,k.exec (b.depth _ m)⟩
  obtain ⟨us,g⟩ := e
  refine ⟨_,g,v,b.native,?_⟩
  obtain ⟨l,t⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp g)
  exact List.forall₂_iff_get.mpr ⟨l,fun i a c => (assigned_iff p b (List.getElem_mem a)).mp (t i a c)⟩

namespace Indexed
variable (q : Indexed C N w ts us)
include q

theorem highs (i : ℕ) : (∃ u ∈ us, i ∈ Charge.trace u) ↔ i < w.high.length := by
  constructor
  · rintro ⟨u,l,g⟩
    obtain ⟨t,_,e⟩ := Table.memberRight q.paired l
    obtain ⟨_,_,f⟩ := (e.high q.high_order i).mp g
    exact (List.getElem?_eq_some_iff.mp f).choose
  intro l
  obtain ⟨t,h,v⟩ := List.mem_flatMap.mp ((q.high _).mp (List.getElem_mem l))
  obtain ⟨u,r,e⟩ := Table.memberLeft q.paired h
  exact ⟨u,r,(e.high q.high_order i).mpr ⟨_,v,List.getElem?_eq_getElem l⟩⟩

theorem lows (p : C.Correct N) (i : ℕ) : (∃ u ∈ us, i ∈ oldLeaves u) ↔ i < w.old.length := by
  have v (t) (l : t ∈ ts) : Codec.Native N (values t) :=
    fun x h => q.native x (List.mem_flatMap.mpr ⟨_,l,h⟩)
  constructor
  · rintro ⟨u,l,g⟩
    obtain ⟨t,m,e⟩ := Table.memberRight q.paired l
    obtain ⟨_,_,_,_,f⟩ := (e.low p q.valid (v t m) i).mp g
    exact (List.getElem?_eq_some_iff.mp f).choose
  intro l
  have h : w.old[i] ∈ C.directory (ts.flatMap values) := q.old ▸ List.getElem_mem l
  obtain ⟨a,b,c⟩ := Table.inside.mp h
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp b
  obtain ⟨t,j,m⟩ := List.mem_flatMap.mp k
  obtain ⟨u,r,e⟩ := Table.memberLeft q.paired j
  exact ⟨_,r,(e.low p q.valid (v t j) i).mpr ⟨x,m,_,c,List.getElem?_eq_getElem l⟩⟩

theorem dense (p : C.Correct N) (j : ℕ) :
    Codec.UsedIndex w.old.length us j ↔ j < w.old.length+w.high.length := by
  constructor
  · rintro ⟨u,m,k|⟨i,k,rfl⟩⟩
    · exact ((q.lows p j).mp ⟨_,m,k⟩).trans_le (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left ((q.highs i).mp ⟨_,m,k⟩) _
  intro b
  by_cases l : j < w.old.length
  · obtain ⟨u,m,k⟩ := (q.lows p j).mpr l
    exact ⟨u,m,.inl k⟩
  obtain ⟨u,m,k⟩ := (q.highs (j-w.old.length)).mpr (by omega)
  exact ⟨u,m,.inr ⟨_,k,by omega⟩⟩

end Indexed
end R5Z.Cantor.Named
