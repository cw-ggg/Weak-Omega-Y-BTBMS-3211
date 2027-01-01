import R5ZCantorFiniteTree
/-! Compress only the old names of a batch, keeping the head keys unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Named
open Ordinal hiding zero
open scoped Ordinal
variable {H α : Type} [LinearOrder H] [LinearOrder α]
variable {C : Codec α} {N : Names α} {w : Books H α} {n : ℕ} {ts : List (Named H α)}

def lowerTails (C : Codec α) (n : ℕ) (ts : List (Named H α)) :=
  across C C some (C.low (books C n ts).old) n ts

theorem lower_names (p : C.Ready N) (o : w.old.Pairwise (· < ·)) :
    Respect N some (C.low w.old) w ∧ Undo (C.low w.old) (C.high w.old) w.old ∧
    w.old.mapM (C.low w.old) = some ((List.range w.old.length).map C.tag) := by
  have column {x : α} (m : x ∈ w.old) : C.low w.old x = some (C.tag (w.old.idxOf x)) := by
    rw [Codec.low,(Table.lookup o).mpr (List.getElem?_idxOf m)];rfl
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro a _ b _ l i j e r
    rwa [← Option.some.inj e,← Option.some.inj r]
  · intro x m y g h a b e r
    rw [column m] at e
    rw [column g] at r
    rw [← Option.some.inj e,← Option.some.inj r]
    exact p.tag_order ((Table.lookup_lt o (List.getElem?_idxOf m) (List.getElem?_idxOf g)).mpr h)
  · intro x m y e
    rw [column m] at e
    rw [← Option.some.inj e,p.tag,Small.epsilon]
  · intro x m y e
    rw [column m] at e
    rw [← Option.some.inj e,Codec.high,p.index,Option.bind_some,List.getElem?_idxOf m]
  apply Table.map_iff.mpr
  refine List.forall₂_iff_get.mpr ⟨by simp,fun i a b => ?_⟩
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range,Codec.low,
    (Table.lookup o).mpr (List.getElem?_eq_getElem a),Option.map_some]

theorem lower_tails (p : C.Ready N) (a : RawOrder N) (s : Admissible N n ts) :
    let w := books C n ts
    ∃ rs, lowerTails C n ts = some rs ∧ Admissible N n rs ∧ SmallTails N rs ∧
      (books C n rs).high = w.high ∧ (books C n rs).old = (List.range w.old.length).map C.tag ∧
      ts.mapM (mapAt some (C.lower w.old) n) = some rs ∧
      rs.mapM (mapAt some (C.rename (C.high w.old)) n) = some ts ∧
      Equivalent C N C N w (books C n rs) ts rs := by
  let w := books C n ts
  have k : Covers N C ts w := covers p s.toInput
  obtain ⟨z,u,j⟩ := lower_names (w:=w) p k.valid.order
  have total : ∃ rs, lowerTails C n ts = some rs := by
    apply (across_iff p p a a s z).mpr
    rw [← k.old]
    exact ⟨fun _ _ => ⟨_,rfl⟩, Table.map_all.mp ⟨_,j⟩⟩
  obtain ⟨rs,e⟩ := total
  have i : Undo some some w.high := by rintro x _ y d;rw [Option.some.inj d]
  obtain ⟨h,l,_,r,y⟩ := exchange p p a a s z i u e
  obtain ⟨m,v⟩ := Books.translated.mp l
  have eq := Option.some.inj (v.symm.trans j)
  have high : (books C n rs).high = w.high := by
    have self : ∀ xs : List H, xs.mapM (some : H → Option H) = some xs := by
      intro xs;induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    exact Option.some.inj (m.symm.trans (self w.high))
  refine ⟨rs,e,h,?_,high,eq,(across_eq p p a a s z).symm.trans e,r,y⟩
  rw [indexed_leaves p h.toInput,eq]
  intro x mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,rfl,p.index _⟩

end R5Z.Cantor.Named
