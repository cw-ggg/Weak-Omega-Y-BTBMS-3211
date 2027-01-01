import R5ZCantorOrdered
/-! Joint promotion at the boundary between zone extraction and reinstallation.
    The supplied height bounds the input syntax only. Demotion reads its own budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget table)
open R5Z.Cantor.Small (limit)
variable {H α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {u : Layer} {s : Named H α} {x : α} {n : ℕ}
variable {ts : List (Named H α)} {us : List Layer} {xs : List α}

def demoteOne (C : Codec α) (w : Books H α) (x : α) := do
  let a ← C.labels x
  unassign C w (a.budget+1) (ChargeLabel.read w.old.length a)

def demote (C : Codec α) (w : Books H α) (xs : List α) := xs.mapM (demoteOne C w)

variable [LinearOrder H] [LinearOrder α]

def promote (C : Codec α) (n : ℕ) (ts : List (Named H α)) :=
  (indexAll C n ts).bind (C.writeLayers (books C n ts).old.length (fuel C n ts))

theorem recover (p : C.Correct N) (e : Matched C N w s u) (v : Valid w.old.length u)
    (l : Table.Valid N.score w.old) (r : w.high.Pairwise (· < ·))
    (b : budget u ≤ n) (g : C.writeLayer w.old.length n u = some x) : demoteOne C w x = some s := by
  obtain ⟨a,k,_,_,f⟩ := p.place v b
  obtain rfl := Option.some.inj (g.symm.trans k)
  obtain ⟨t,i,h⟩ := p.decoded f
  have ok : Normal Small.score t.term := h.symm ▸ v.normal
  have y := v.read_eq h
  have q : budget (ChargeLabel.read w.old.length t) ≤ t.budget+1 :=
    ChargeLabel.read_budget ok (.inl t.bound)
  rw [y] at q
  change (C.labels (N.raw a)).bind _ = _
  rw [i,Option.bind_some,y]
  exact e.1.back p l r e.2 q

theorem Indexed.demote_all (q : Indexed C N w ts us) (p : C.Correct N)
    (v : Codec.Fits w.old.length n us) (g : C.writeLayers w.old.length n us = some xs) :
    demote C w xs = some ts := by
  obtain ⟨l,e⟩ := List.forall₂_iff_get.mp q.paired
  obtain ⟨l',e'⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp g)
  apply Table.map_iff.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨(l.trans l').symm,fun i a c => ?_⟩
  have z : i < us.length := by omega
  obtain ⟨m,b⟩ := v _ (List.getElem_mem z)
  have k : Codec.Native N (values ts[i]) := fun x t => q.native x
    (List.mem_flatMap.mpr ⟨_,List.getElem_mem c,t⟩)
  exact recover p ⟨e i c z,k⟩ m q.valid q.high_order b (e' i z a)

structure Admissible (N : Names α) (n : ℕ) (ts : List (Named H α)) : Prop extends Input N n ts where
  ordered : ∀ t ∈ ts, Ordered t

theorem roundtrip (p : C.Ready N) (r : RawOrder N) (s : Admissible N n ts) :
    let w := books C n ts
    ∃ xs, promote C n ts = some xs ∧ demote C w xs = some ts ∧ Codec.Native N xs ∧
      (∀ x ∈ xs, N.score x < limit) ∧ C.resolveWidth xs = some (w.old.length + w.high.length) ∧
      C.directory xs = (List.range (w.old.length + w.high.length)).map C.tag := by
  obtain ⟨us,g,z⟩ := indexed p s.toInput
  have k := z.fit p.toCorrect r s.depth s.ordered
  obtain ⟨xs,e⟩ := p.toCorrect.layers k
  obtain ⟨a,b,_⟩ := p.toCorrect.native_layers k e
  exact ⟨xs,by rw [promote,g,Option.bind_some,e],z.demote_all p.toCorrect k e,a,b,
    p.layer_exact k e (z.dense p.toCorrect)⟩

end R5Z.Cantor.Named
