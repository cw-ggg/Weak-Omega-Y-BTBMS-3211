import R5ZCantorRun
/-! Non-atomic calls of `Translator::value` reduce to actual, strictly smaller ε inputs.
The weak endpoint here is a Cantor expression with native weak words as leaves. -/
set_option autoImplicit false
namespace R5Z.Cantor.BT
open Ordinal hiding zero
open scoped Ordinal
open R5WReselectReview (Cut)
open R5Translator (Translation)
open BTBMS (Forest)
open R5TriProbe (R)
variable (f : Translation)

def toY (x : Forest) := changeNames f.toWeak (cnf x)

def toB (s : Sized (List ℕ)) : Option Forest := (changeNames f.toOrdinary s).map expand

variable {x : Cut} {s : Sized (List ℕ)}

theorem soundY (h : toY f x.val.val = some s) :
    Normal Y.score s.term ∧ val Y.score s.term = R x := by
  have q := change_iff.mp (show ∃ t, changeNames f.toWeak (cnf x.val.val) = some t ∧ t.term = s.term
    from ⟨s,h,rfl⟩)
  have b := pair f ((transfer f _).mpr q)
  exact ⟨b.1.mpr (read x).1,b.2.trans (read x).2⟩

theorem soundB {z : Forest} (p : Normal Y.score s.term) (h : toB f s = some z) :
    ∃ x : Cut, x.val.val = z ∧ R x = val Y.score s.term := by
  obtain ⟨b,w,rfl⟩ := Option.map_eq_some_iff.mp h
  have q := pair f (change_iff.mp (show ∃ t, changeNames f.toOrdinary s = some t ∧ t.term = b.term
    from ⟨b,w,rfl⟩))
  obtain ⟨u,k,r⟩ := output b (q.1.mp p)
  exact ⟨u,k.symm,r.trans q.2.symm⟩

theorem both (p : Normal Y.score s.term) (x : Cut) : toB f s = some x.val.val ↔
    ∃ t, toY f x.val.val = some t ∧ t.term = s.term := by
  rw [toY,← change_inverse f.inverse s (cnf x.val.val)]
  constructor
  · intro h
    obtain ⟨b,w,k⟩ := Option.map_eq_some_iff.mp h
    have q := pair f (change_iff.mp (show ∃ t, changeNames f.toOrdinary s = some t ∧ t.term = b.term
      from ⟨b,w,rfl⟩))
    exact ⟨b,w,by rw [← k,cnf_expand b (q.1.mp p)]⟩
  · rintro ⟨b,w,k⟩
    have q := pair f (change_iff.mp (show ∃ t, changeNames f.toOrdinary s = some t ∧ t.term = b.term
      from ⟨b,w,rfl⟩))
    obtain ⟨u,e,r⟩ := output b (q.1.mp p)
    rw [k,(read x).2] at r
    have eq : u = x := B.unique r
    rw [toB,w,Option.map_some,e,eq]

theorem atom_iff (x : Cut) : (∃ b, (cnf x.val.val).term = .atom b) ↔ ω ^ R x = R x := by
  rw [← (read x).1.fixed,(read x).2]

theorem exactly (x : Cut) : (∃ t, toY f x.val.val = some t) ↔
    ∀ z ∈ leaves (cnf x.val.val).term, ∃ y, f.toWeak z = some y := accepts

theorem calls (x : Cut) (non : ω ^ R x ≠ R x) {z : Forest}
    (h : z ∈ leaves (cnf x.val.val).term) :
    ∃ y : Cut, y.val.val = z ∧ ω ^ R y = R y ∧ R y < R x ∧ z < x.val.val := by
  have p := (read x).1
  obtain ⟨y,rfl,u⟩ := B.fixed (supported p z h).1
  have ne : ∀ b, (cnf x.val.val).term ≠ .atom b := fun b e => non ((atom_iff x).mp ⟨b,e⟩)
  have small := normal_smaller p ne _ h
  rw [B.read,(read x).2] at small
  exact ⟨y,rfl,u,small,(R5TriProbe.compare _ _).mp small⟩

theorem total : (∀ x : Cut, ∃ t, toY f x.val.val = some t) ↔
    ∀ x : Cut, ω ^ R x = R x → ∃ s, f.toWeak x.val.val = some s := by
  constructor
  · intro h x u
    obtain ⟨b,e⟩ := (atom_iff x).mpr u
    have w : B.score b = R x := by rw [← (read x).2,e,val_atom]
    have eq : b = x.val.val := B.identify _ _ (by rw [w,u]) (w.trans (b_score x).symm)
    exact (exactly f x).mp (h x) _ (by rw [e,eq];exact List.mem_singleton_self _)
  · intro h x
    apply (exactly f x).mpr
    intro b p
    obtain ⟨y,rfl,u⟩ := B.fixed (supported (read x).1 b p).1
    exact h y u

end R5Z.Cantor.BT
