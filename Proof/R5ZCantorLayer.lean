import R5ZCantorSequence
import R5ZChargeLabel
/-! Materialize a layer as a native value, read its actual names, and move it between domains. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor.Codec
open R5Z.Cantor.Small (Label score limit)
open R5Z.ChargeLabel (Layer Valid budget table writeAt oldLeaves)
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {m n : ℕ} {u v : Layer} {x : α} {y : β}

def writeLayer (C : Codec α) (m n : ℕ) (u : Layer) := C.build (writeAt m n u)

def readLayer (C : Codec α) (m : ℕ) (x : α) := (C.labels x).map (ChargeLabel.read m)

namespace Correct
variable (p : C.Correct N) (q : D.Correct M)
include p

theorem place (v : Valid m u) (b : budget u ≤ n) :
    ∃ a : N.point, C.writeLayer m n u = some (N.raw a) ∧ N.rank a = (table m).val u ∧
      N.rank a < limit ∧ C.Encoded (N.raw a) (ChargeLabel.write m u) := by
  obtain ⟨a,g,h,k⟩ := p.realize v.normal
  exact ⟨a,by rw [writeLayer,ChargeLabel.write_exact b,g],h.trans v.rank,p.small k,k⟩

theorem read_placed (v : Valid m u) (k : C.Encoded x (ChargeLabel.write m u)) :
    C.readLayer m x = some u := by
  obtain ⟨t,r,e⟩ := p.decoded k
  have a := (ChargeLabel.graph m t u).mp ⟨v,e.symm⟩
  exact Option.map_eq_some_iff.mpr ⟨_,r,a.2⟩

theorem layer {a : N.point} (l : N.rank a < limit) (m : ℕ) :
    ∃ u, C.readLayer m (N.raw a) = some u ∧ Valid m u ∧ N.rank a = (table m).val u ∧
      C.Encoded (N.raw a) (ChargeLabel.write m u) ∧
      ∀ n, budget u ≤ n → C.writeLayer m n u = some (N.raw a) := by
  obtain ⟨t,g,h,v,r⟩ := p.integer l
  obtain ⟨s,e⟩ := ChargeLabel.read_spec m v
  have k : C.Encoded (N.raw a) (ChargeLabel.write m (ChargeLabel.read m t)) := by
    rw [Encoded,e];exact h
  refine ⟨_,p.read_placed s k,s,?_,k,?_⟩
  · rw [← s.rank,e,r]
  · intro n b
    rw [writeLayer,ChargeLabel.write_exact b,p.build_tag k]

theorem layer_graph (a : N.point) (b : budget u ≤ n) :
    (Valid m u ∧ C.writeLayer m n u = some (N.raw a)) ↔
      N.rank a < limit ∧ C.readLayer m (N.raw a) = some u := by
  constructor
  · rintro ⟨v,g⟩
    obtain ⟨z,t,_,l,k⟩ := p.place v b
    obtain rfl := N.inject (Option.some.inj (g.symm.trans t))
    exact ⟨l,p.read_placed v k⟩
  rintro ⟨l,h⟩
  obtain ⟨w,k,v,_,_,e⟩ := p.layer l m
  obtain rfl := Option.some.inj (h.symm.trans k)
  exact ⟨v,e _ b⟩

theorem layer_member (v : Valid m u) (b : budget u ≤ n) (g : C.writeLayer m n u = some x)
    (e : α) : e ∈ leaves (C.read x).term ↔
      ∃ j, (j ∈ oldLeaves u ∨ ∃ i ∈ Charge.trace u, j = m+i) ∧ e = C.tag j ∧ C.index e = some j := by
  obtain ⟨a,k,_,_,h⟩ := p.place v b
  obtain rfl := Option.some.inj (g.symm.trans k)
  rw [p.exact h,v.written]
  exact exists_congr fun j => by rw [v.support]

include q in
theorem across_layer (v : Valid m u) (b : budget u ≤ n) (g : C.writeLayer m n u = some x) :
    ∃ y, C.changeSmall D x = some y ∧ D.writeLayer m n u = some y ∧
      D.readLayer m y = some u ∧ D.changeSmall C y = some x ∧ M.score y = N.score x := by
  obtain ⟨a,k,r,_,h⟩ := p.place v b
  obtain rfl := Option.some.inj (g.symm.trans k)
  obtain ⟨z,j,s,_,w⟩ := q.place v b
  exact ⟨_,p.materialize q h w,j,q.read_placed v w,q.materialize p w h,by rw [N.read,M.read,r,s]⟩

end Correct
end R5Z.Cantor.Codec
