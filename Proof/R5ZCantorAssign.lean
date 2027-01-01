import R5ZCantorNamed
/-! Replace high heads by indices and compress the low tails with the other dictionary. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor.Named
open R5Z.Cantor.Small (Label score)
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {H α : Type} [LinearOrder H] [LinearOrder α]
variable {C : Codec α} {N : Names α} {w : Books H α}
variable {ts : List (Named H α)} {t : Named H α} {n : ℕ} {u : Layer}

def lowerTail (x : Label) : Layer := .low ((pieces x).map Sized.term)

def assignStep (C : Codec α) (w : Books H α) (prev : Named H α → Option Layer) :
    Named H α → Option Layer
  | .tail x => (Table.compress w.old (C.read x)).map lowerTail
  | .node h s t => do
    let i ← Table.number w.high h
    let a ← prev s
    let b ← prev t
    return .tree i a b

def assign (C : Codec α) (w : Books H α) : ℕ → Named H α → Option Layer :=
  Nat.rec (motive := fun _ => Named H α → Option Layer) (fun _ => none)
    (fun _ => assignStep C w)

inductive Assigned (C : Codec α) (w : Books H α) : Named H α → Layer → Prop where
  | tail {x a} (e : Table.compress w.old (C.read x) = some a) :
      Assigned C w (.tail x) (.low (parts a.term))
  | node {h i s t a b} (k : Table.number w.high h = some i)
      (left : Assigned C w s a) (right : Assigned C w t b) :
      Assigned C w (.node h s t) (.tree i a b)

theorem Assigned.exec (e : Assigned C w t u) (b : height t ≤ n) : assign C w n t = some u := by
  induction e generalizing n with
  | tail g =>
    change 1 ≤ n at b
    cases n with
    | zero => omega
    | succ i =>
      change Option.map lowerTail _ = _
      rw [g,Option.map_some,lowerTail,term_parts]
  | @node h i s t a c k _ _ l r =>
    change max (height s) (height t) + 1 ≤ n at b
    cases n with
    | zero => omega
    | succ j =>
      change assignStep C w (assign C w j) (.node h s t) = _
      rw [assignStep,k,l (n:=j) (by omega),r (n:=j) (by omega)]
      rfl

theorem Covers.complete (v : Covers N C ts w) (l : heads t ⊆ ts.flatMap heads)
    (r : values t ⊆ ts.flatMap values) : ∃ u, Assigned C w t u := by
  induction t with
  | tail x =>
    have m : x ∈ ts.flatMap values := r (List.mem_singleton_self _)
    have a : ∃ u, Table.compress w.old (C.read x) = some u := by
      rw [v.old];exact Table.full (List.mem_map_of_mem m)
    obtain ⟨u,k⟩ := a
    exact ⟨_,.tail k⟩
  | node h a b ha hb =>
    change h :: (heads a ++ heads b) ⊆ _ at l
    change values a ++ values b ⊆ _ at r
    have m := (v.high h).mpr (l List.mem_cons_self)
    obtain ⟨_,g⟩ := ha (fun _ k => l (List.mem_cons_of_mem _ (List.mem_append_left _ k)))
      (fun _ k => r (List.mem_append_left _ k))
    obtain ⟨_,j⟩ := hb (fun _ k => l (List.mem_cons_of_mem _ (List.mem_append_right _ k)))
      (fun _ k => r (List.mem_append_right _ k))
    exact ⟨_,.node ((Table.lookup v.high_order).mpr (List.getElem?_idxOf m)) g j⟩

theorem assigned_iff (p : C.Ready N) (b : Input N n ts) (m : t ∈ ts) :
    assign C (books C n ts) n t = some u ↔ Assigned C (books C n ts) t u := by
  refine ⟨fun g => ?_,fun e => e.exec (b.depth _ m)⟩
  obtain ⟨a,k⟩ := (covers p b).complete (t:=t) (fun _ l => List.mem_flatMap.mpr ⟨_,m,l⟩)
    (fun _ l => List.mem_flatMap.mpr ⟨_,m,l⟩)
  rwa [Option.some.inj (g.symm.trans (k.exec (b.depth _ m)))]

end R5Z.Cantor.Named
