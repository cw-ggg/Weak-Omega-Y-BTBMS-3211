import R5ZZoneYRunZero
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
variable {g k : Zones}

def Signed (g : Zones) := ∀ m ds v, Cell.hole m ds v ∈ g → 0 < m

theorem Legal.signed (a : Legal p pre g) (b : Above 0 pre) : Signed g := by
  induction a with
  | nil => simp [Signed]
  | @keep pre g x m _ l _ ih =>
    have h : 0 < x := by unfold limit at l;split at l <;> omega
    have d := ih (above_append.mpr ⟨b,by simpa [Above] using h⟩)
    simpa [Signed] using d
  | @hole pre g m ds v q o _ _ ih =>
    have y : 0 < m := by
      obtain ⟨_,u,v,k,_⟩ := List.find?_eq_some_iff_append.mp o
      apply b _;apply List.mem_reverse.mp;rw [k];simp
    have c := ih (above_append.mpr ⟨b,fun _ j => y.trans (q.data.1 _ j)⟩)
    intro x ks t h;rcases List.mem_cons.mp h with h|h
    · exact (Cell.hole.inj h).1.symm ▸ y
    exact c _ _ _ h

theorem signed (h : R5ZYZone.Internal w) (p : Bool) : Signed (atHead p w) := by
  obtain ⟨g,e,a,_⟩ := actual h p
  rw [e];simpa [Signed,front] using a.signed (by simp [Above])

theorem signed_refill (a : Signed g) (ys : Blocks) : Signed (refill g ys) := by
  induction g generalizing ys with
  | nil => exact a
  | cons c g ih =>
    have q := ih (fun _ _ _ h => a _ _ _ (.tail _ h))
    cases c with
    | keep => rw [refill_keep];simpa [Signed] using q ys
    | hole m ds v =>
      rw [refill_hole];intro i d t b
      rcases List.mem_cons.mp b with b|b
      · rw [(Cell.hole.inj b).1];exact a m ds v List.mem_cons_self
      exact q _ _ _ _ b

theorem signed_unique (a : Signed g) (b : Signed k) (e : body g = body k)
    (d : kids g = kids k) (f : values g = values k) : g = k := by
  induction g generalizing k with
  | nil => cases k <;> first | rfl | simp [body] at e
  | cons c g ih =>
    cases k with
    | nil => simp [body] at e
    | cons t k =>
      have q := ih (k:=k) (fun _ _ _ m => a _ _ _ (.tail _ m)) (fun _ _ _ m => b _ _ _ (.tail _ m))
      cases c with
      | keep x =>
        cases t with
        | keep y =>
          simp [body] at e
          exact congrArg₂ List.cons (congrArg Cell.keep e.1) (q e.2 d f)
        | hole m ds v =>
          have l := b m ds v List.mem_cons_self
          have z : (x : ℤ) = -(m : ℤ) := (List.cons.inj e).1
          omega
      | hole m ds v =>
        cases t with
        | keep x =>
          have l := a m ds v List.mem_cons_self
          have z : -(m : ℤ) = (x : ℤ) := (List.cons.inj e).1
          omega
        | hole n es y =>
          have z : -(m : ℤ) = -(n : ℤ) := (List.cons.inj e).1
          have l : ds = es := (List.cons.inj d).1
          have r : v = y := (List.cons.inj f).1
          have j := q (List.cons.inj e).2 (List.cons.inj d).2 (List.cons.inj f).2
          rw [j,l,r,show m = n by omega]

theorem unique_head (a : R5ZYZone.Internal w) (b : R5ZYZone.Internal t)
    (e : body (atHead p w) = body (atHead p t)) (d : kids (atHead p w) = kids (atHead p t))
    (f : values (atHead p w) = values (atHead p t)) : w = t := by
  have z := congrArg render (signed_unique (signed a p) (signed b p) e d f)
  rw [restore a,restore b] at z;exact (List.cons.inj (List.cons.inj z).2).2

end R5ZZoneYRun
