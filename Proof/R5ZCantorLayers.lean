import R5ZCantorLayer
/-! The exact indices of a joint list of promoted zones, allowing gaps. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor.Codec
open R5Z.Cantor.Small (limit)
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {m n : ℕ} {us : List Layer} {xs : List α}

def Fits (m n : ℕ) (us : List Layer) := ∀ u ∈ us, Valid m u ∧ budget u ≤ n

def UsedIndex (m : ℕ) (us : List Layer) (j : ℕ) :=
  ∃ u ∈ us, j ∈ oldLeaves u ∨ ∃ i ∈ Charge.trace u, j = m+i

def writeLayers (C : Codec α) (m n : ℕ) (us : List Layer) := us.mapM (C.writeLayer m n)

def readLayers (C : Codec α) (m : ℕ) (xs : List α) := xs.mapM (C.readLayer m)

namespace Correct
variable (p : C.Correct N) (h : Fits m n us)
include p h

theorem layers : ∃ xs, C.writeLayers m n us = some xs := by
  apply Table.map_all.mpr
  intro u e
  obtain ⟨_,k,_⟩ := p.place (h u e).1 (h u e).2
  exact ⟨_,k⟩

theorem native_layers (g : C.writeLayers m n us = some xs) :
    Native N xs ∧ (∀ x ∈ xs, N.score x < limit) ∧ C.readLayers m xs = some us := by
  have v (x) (j : x ∈ xs) : ∃ a : N.point, N.raw a = x ∧ N.rank a < limit := by
    obtain ⟨u,e,b⟩ := Table.memberRight (Table.map_iff.mp g) j
    obtain ⟨a,k,_,l,_⟩ := p.place (h u e).1 (h u e).2
    exact ⟨_,Option.some.inj (k.symm.trans b),l⟩
  refine ⟨fun x j => (v x j).imp fun _ b => b.1,?_,?_⟩
  · intro x j
    obtain ⟨a,rfl,l⟩ := v _ j
    rwa [N.read]
  apply Table.reverse_map g
  intro u e x b
  obtain ⟨a,k,_,_,w⟩ := p.place (h u e).1 (h u e).2
  rw [← Option.some.inj (k.symm.trans b)]
  exact p.read_placed (h u e).1 w

theorem change_layers (q : D.Correct M) (g : C.writeLayers m n us = some xs) :
    ∃ ys, xs.mapM (C.changeSmall D) = some ys ∧ D.writeLayers m n us = some ys ∧
      D.readLayers m ys = some us ∧ ys.mapM (D.changeSmall C) = some xs := by
  obtain ⟨ys,k⟩ := q.layers h
  have z : ∀ x ∈ xs, ∀ y, C.changeSmall D x = some y → D.changeSmall C y = some x := by
    intro x e y a
    obtain ⟨u,w,r⟩ := Table.memberRight (Table.map_iff.mp g) e
    obtain ⟨_,l,_,_,b,_⟩ := p.across_layer q (h u w).1 (h u w).2 r
    rwa [Option.some.inj (a.symm.trans l)]
  have a : xs.mapM (C.changeSmall D) = some ys := by
    obtain ⟨lu,gu⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp g)
    obtain ⟨lv,gv⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp k)
    apply Table.map_iff.mpr
    apply List.forall₂_iff_get.mpr
    refine ⟨lu.symm.trans lv,fun i b c => ?_⟩
    have l : i < us.length := by omega
    obtain ⟨v,e⟩ := h _ (List.getElem_mem l)
    obtain ⟨_,w,r,_⟩ := p.across_layer q v e (gu i l b)
    exact w.trans (r.symm.trans (gv i l c))
  exact ⟨ys,a,k,(q.native_layers h k).2.2,Table.reverse_map a z⟩

end Correct

namespace Ready
variable [LinearOrder α] (p : C.Ready N) (h : Fits m n us) (g : C.writeLayers m n us = some xs)
include p h g

theorem layer_indices (j : ℕ) : C.tag j ∈ C.directory xs ↔ UsedIndex m us j := by
  rw [directory,Table.inside]
  constructor
  · rintro ⟨a,e,w⟩
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp e
    obtain ⟨u,k,b⟩ := Table.memberRight (Table.map_iff.mp g) l
    obtain ⟨i,r,q,_⟩ := (p.toCorrect.layer_member (h u k).1 (h u k).2 b _).mp w
    rw [p.toCorrect.tag_inj q];exact ⟨u,k,r⟩
  rintro ⟨u,k,r⟩
  obtain ⟨x,l,b⟩ := Table.memberLeft (Table.map_iff.mp g) k
  exact ⟨_,List.mem_map_of_mem l,(p.toCorrect.layer_member (h u k).1 (h u k).2 b _).mpr
    ⟨j,r,rfl,p.index j⟩⟩

theorem layer_width : ∃ k, C.resolveWidth xs = some k ∧
    ∀ w, k ≤ w ↔ ∀ j, UsedIndex m us j → j < w := by
  obtain ⟨v,s,_⟩ := p.toCorrect.native_layers h g
  obtain ⟨k,u,b⟩ := p.safe_width v s
  refine ⟨_,u,fun w => (b w).trans ⟨?_,?_⟩⟩
  · exact fun e j z => e _ ((p.layer_indices h g j).mpr z) j rfl
  rintro e _ l j rfl
  exact e _ ((p.layer_indices h g j).mp l)

theorem layer_exact {r : ℕ} (u : ∀ j, UsedIndex m us j ↔ j < m+r) :
    C.resolveWidth xs = some (m+r) ∧ C.directory xs = (List.range (m+r)).map C.tag := by
  obtain ⟨k,e,b⟩ := p.layer_width h g
  have l : k = m+r := le_antisymm ((b _).mpr fun j z => (u j).mp z)
    (le_of_not_gt fun t => lt_irrefl k ((b k).mp le_rfl k ((u k).mpr t)))
  obtain ⟨v,s,_⟩ := p.toCorrect.native_layers h g
  refine ⟨by rwa [l] at e,?_⟩
  apply List.Pairwise.eq_of_mem_iff (p.valid v).order
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun a => p.tag_order a)
  intro y
  rw [List.mem_map]
  constructor
  · intro t
    obtain ⟨i,rfl,_⟩ := (p.safe_directory v).mp s y t
    exact ⟨i,List.mem_range.mpr ((u i).mp ((p.layer_indices h g i).mp t)),rfl⟩
  rintro ⟨i,k,rfl⟩
  exact (p.layer_indices h g i).mpr ((u i).mpr (List.mem_range.mp k))

end Ready
end R5Z.Cantor.Codec
