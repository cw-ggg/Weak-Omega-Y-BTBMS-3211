import R5ZCantorDense
/-! Undo both tables in preorder. Old names fill genuine CNF tails and high names label nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor.Named
open R5Z.Cantor.Small (Label score)
open R5Z.ChargeLabel (Layer Term Valid budget oldLeaves copyAt)
variable {H α : Type} {C : Codec α} {N : Names α} {w : Books H α}
variable {ts : List (Named H α)} {us : List Layer} {n : ℕ} {u : Layer} {t : Named H α}

def unassignStep (C : Codec α) (w : Books H α) (n : ℕ) (prev : Layer → Option (Named H α)) :
    Layer → Option (Named H α)
  | .low l => (Table.expand w.old (copyAt n (number l))).map fun a => .tail (C.write a)
  | .tree i a b => do
    let h ← w.high[i]?
    let x ← prev a
    let y ← prev b
    return .node h x y

def unassign (C : Codec α) (w : Books H α) : ℕ → Layer → Option (Named H α) :=
  Nat.rec (motive := fun _ => Layer → Option (Named H α)) (fun _ => none)
    (fun k => unassignStep C w (k+1))

variable [LinearOrder H] [LinearOrder α]

theorem Assigned.back (k : Assigned C w t u) (p : C.Correct N)
    (v : Table.Valid N.score w.old) (o : w.high.Pairwise (· < ·))
    (s : Codec.Native N (values t)) (b : budget u ≤ n) :
    unassign C w n u = some t := by
  induction k generalizing n with
  | @tail x a e =>
    obtain ⟨z,e'⟩ := s _ (List.mem_singleton_self _)
    subst x
    have h := (p.read z).1
    have f := (Table.compressed v h e).1
    rw [budget,f.rebuild] at b
    cases n with
    | zero => exact ((depth_pos _).not_ge b).elim
    | succ i =>
      obtain ⟨c,g,r⟩ := (Table.roundtrip v.order (C.read (N.raw z)) (ChargeLabel.sized a.term)).mp
        ⟨a,e,rfl⟩
      have q : Normal N.score c.term := by rwa [r]
      obtain ⟨j,l,d⟩ := p.write c q
      have y := N.unique (d.trans ((congrArg (val N.score) r).trans (p.read z).2))
      change unassignStep C w (i+1) (unassign C w i) (.low (parts a.term)) = _
      rw [unassignStep,f.rebuild,ChargeLabel.copy_exact b,g,Option.map_some,l,y]
  | @node h j s₁ s₂ a c e _ _ left right =>
    change Codec.Native N (values s₁ ++ values s₂) at s
    rw [budget] at b
    cases n with
    | zero => omega
    | succ i =>
      have l := left (n:=i) (fun z g => s z (List.mem_append_left _ g)) (by omega)
      have r := right (n:=i) (fun z g => s z (List.mem_append_right _ g)) (by omega)
      change unassignStep C w (i+1) (unassign C w i) (.tree j a c) = _
      rw [unassignStep,(Table.lookup o).mp e,l,r]
      rfl

theorem Indexed.back (q : Indexed C N w ts us) (p : C.Correct N)
    (b : ∀ u ∈ us, budget u ≤ n) : us.mapM (unassign C w n) = some ts := by
  obtain ⟨l,e⟩ := List.forall₂_iff_get.mp q.paired
  apply Table.map_iff.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨l.symm,fun i a c => ?_⟩
  exact (e i c a).back p q.valid q.high_order
    (fun x m => q.native x (List.mem_flatMap.mpr ⟨_,List.getElem_mem c,m⟩))
    (b _ (List.getElem_mem a))

end R5Z.Cantor.Named
