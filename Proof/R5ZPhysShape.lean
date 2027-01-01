import R5ZPhysFixed

/-! 原生附高和高段的非空列，及保护中最低替代件的形状。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {g : Port} {m : Scope} {H F E : Forest} {p j k n : ℕ} {c : ColAddr} {e : EntryAddr}
  {X : Stack} {v : Column} {Y : Fees Forest}

theorem empty_formed : Formed Tree.empty := .node (by simp) (by simp)

theorem inner_formed (h : CondI E) (a : E.entryAt e = some (p,H)) : Formed H := by
  induction u : sizeOf H using Nat.strongRecOn generalizing e H p with
  | ind n ih =>
    cases H with
    | node T =>
      have m := (Tree.mem_entryAddrs_iff E e).mpr (Option.isSome_iff_exists.mpr ⟨_,a⟩)
      refine .node (fun c r => ?_) ?_
      · have ne : forest T ≠ Tree.empty := by
          intro eq
          have y : T = [] := Tree.node.inj eq
          rw [y] at r;contradiction
        obtain ⟨q,b,l,rfl,_⟩ := h e m p _ a ne c r
        simp
      intro v y w z
      obtain ⟨q,G⟩ := w
      obtain ⟨i,vi⟩ := List.mem_iff_getElem?.mp y
      obtain ⟨j,wj⟩ := List.mem_iff_getElem?.mp z
      let f : EntryAddr := ⟨⟨e.heightPath,i⟩,j⟩
      have t : E.entryAt f = some (q,G) := by
        unfold f Tree.entryAt Tree.colAt
        simp only [Tree.forestAt_heightPath,Tree.heightAt,a,Option.map_some,Option.bind_some,Tree.cols,vi,wj]
      have lt : sizeOf G < n := by
        have x := List.sizeOf_lt_of_mem y
        have w := List.sizeOf_lt_of_mem z
        rw [Tree.node.sizeOf_spec] at u
        rw [Prod.mk.sizeOf_spec] at w;omega
      exact ih _ lt t rfl

theorem native_body_formed (h : CondI E) (c : ColAddr) : Formed (body E c) := by
  refine Formed.node ?_ ?_
  · intro a u e
    subst a
    have v : ∀ (S : Stack), [] ∉ segment (c.num 0) S := by
      intro S
      induction S with
      | nil => simp [segment]
      | cons y S ih =>
        unfold segment at *
        rw [List.takeWhile_cons];split
        · rename_i g
          exact fun r => (List.mem_cons.mp r).elim (fun e => by subst y;contradiction) ih
        simp
    exact v _ u
  intro v m w r
  obtain ⟨p,H⟩ := w
  have t := List.mem_of_mem_drop (List.takeWhile_subset _ m)
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp t
  obtain ⟨j,z⟩ := List.mem_iff_getElem?.mp r
  cases a : E.forestAt c.path with
  | none => rw [a] at y;exact (by simp [Tree.empty,Tree.cols] at y)
  | some T =>
    rw [a,Option.getD_some] at y
    have w : E.entryAt ⟨⟨c.path,i⟩,j⟩ = some (p,H) := by simp [Tree.entryAt,Tree.colAt,a,y,z]
    exact inner_formed h w

theorem formed_cons (a : v ≠ []) (b : ∀ u ∈ v, Formed u.2) (r : Formed (forest X)) :
    Formed (forest (v :: X)) := by
  cases r with
  | node ne h =>
    refine .node ?_ ?_
    · intro c t;rcases List.mem_cons.mp t with rfl|t
      · exact a
      exact ne c t
    intro c t;rcases List.mem_cons.mp t with rfl|t
    · exact b
    exact h c t

theorem floor_formed (z j x : ℕ) : Formed (mount z (floorFee j x)) := by
  induction j with
  | zero =>
    apply formed_cons (v := [(z,Tree.empty),(x,Tree.empty)]) (X := []) (by simp) _ empty_formed
    simp [empty_formed]
  | succ j ih =>
    rw [mount,floorFee,List.replicate_succ,List.cons_append,Tree.map,Tree.mapCols]
    exact formed_cons (by simp [duo,Tree.mapCol]) (by simp [duo,Tree.mapCol];exact empty_formed) ih

theorem charged_formed (h : m.good g.x) (c : Column) (p : ℕ) (t : Formed H)
    (hit : (g.gate m).test (priceRow m.z c) (fee p (relKey m.z H)) = true) :
    Formed (mount m.z g.lo) := by
  have u : g.lo ≤ relKey m.z H ∧ relKey m.z H ≤ g.upper := (Gate.at_slot.mp hit).2.2
  unfold Port.lo at *
  rw [floorLast] at u ⊢
  split
  · exact floor_formed _ _ _
  next low =>
    rw [if_neg low] at u
    have e : g.upper = relKey m.z H := le_antisymm u.1 u.2
    have r : mount m.z g.upper = H := relKey_injective _ ((g.real_hi h.1).trans e)
    exact r.symm ▸ t

def Proper (Y : Fees Forest) := ∀ u ∈ Y, Formed (ofLex u).2

theorem formed_ledger {L : Ledger} : Formed (decodeRows L) ↔ ∀ Y ∈ L, Y ≠ [] ∧ Proper Y := by
  constructor
  · intro w
    cases w with
    | node a b =>
      intro Y l
      have m : unpack Y ∈ L.map unpack := List.mem_map_of_mem l
      have u := a _ m
      refine ⟨fun e => by subst Y;exact u rfl,?_⟩
      exact fun i t => b _ m _ (List.mem_map_of_mem t)
  intro w
  apply Formed.node
  · intro c v
    obtain ⟨Y,y,rfl⟩ := List.mem_map.mp v
    exact fun t => (w _ y).1 (List.map_eq_nil_iff.mp t)
  intro c v u t
  obtain ⟨Y,y,rfl⟩ := List.mem_map.mp v
  obtain ⟨b,l,rfl⟩ := List.mem_map.mp t
  exact (w _ y).2 _ l

end R5Z.Phys.Protect
