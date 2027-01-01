import R5ZCantorQueryPair
/-! Apply the recursive procedure just to the actual fixed-point leaves of a native term. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries
variable {α β : Type} {N : Names α} {M : Names β} {C : Codec α} {D : Codec β}
variable {f : α → Option β}

def AllFixed (N : Names α) (M : Names β) (f : α → Option β) :=
  ∀ x, Fixed N x → ∃ y, f x = some y ∧ N.score x = M.score y

theorem AllFixed.whole (v : AllFixed N M f) (c : C.Correct N) (d : D.Correct M)
    (x : N.point) : ∃ y : M.point, C.move D f (N.raw x) = some (M.raw y) ∧ N.rank x = M.rank y := by
  classical
  let s := C.read (N.raw x)
  have n : Normal N.score s.term := (c.read x).1
  obtain ⟨u,h⟩ := (accepts (s:=s) (f:=f)).mpr (by
    intro t i
    obtain ⟨a,e,_⟩ := v _ (supported n _ i).1
    exact ⟨a,e⟩)
  let k := fun t => if Fixed N t then f t else none
  have eq : Codec.Keeps N M k := by
    intro t b r
    simp only [k] at r
    split at r
    · next p =>
      obtain ⟨a,o,j⟩ := v _ p
      rw [Option.some.inj (r.symm.trans o)];exact j
    contradiction
  have m : Cantor.run k s.budget s.term = some u.term := by
    refine ((Across.change h).refineGraph (F:=fun i j => k i = some j) ?_).execute
      (fun _ _ e => e) s.bound
    intro t l b a
    exact (if_pos (show Fixed N t from (supported n _ l).1)).trans a
  obtain ⟨y,o,r⟩ := d.write u (normal eq m n)
  exact ⟨y,Option.map_eq_some_iff.mpr ⟨_,h,o⟩,(c.read x).2.symm.trans ((evaluation eq m).1.trans r.symm)⟩

variable [LinearOrder α] [LinearOrder β]
variable {q : Queries α} {r : Queries β} {S : α → Prop} {T : β → Prop}
variable {g : BlockMap α β} {j : BlockMap β α} {read : List α → α} {load : List β → β}

def value (q : Queries α) (C : Codec α) (D : Codec β) (g : BlockMap α β)
    (load : List β → β) := C.move D (q.convert g load)

namespace Pair
variable (a : q.Alphabet N S read) (b : r.Alphabet M T load) (p : Pair q N S r M T g j)
variable (c : C.Correct N) (d : D.Correct M)
include a b p c d

theorem from_left (x : N.point) :
    ∃ y : M.point, q.value C D g load (N.raw x) = some (M.raw y) ∧ N.rank x = M.rank y := by
  refine AllFixed.whole (f:=q.convert g load) ?_ c d x
  intro t v
  obtain ⟨s,e,_,i,_⟩ := p.forward a b v
  exact ⟨s,e,i⟩

theorem from_right (y : M.point) :
    ∃ x : N.point, r.value D C j read (M.raw y) = some (N.raw x) ∧ M.rank y = N.rank x := by
  refine AllFixed.whole (f:=r.convert j read) ?_ d c y
  intro s v
  obtain ⟨t,e,_,i,_⟩ := p.backward a b v
  exact ⟨t,e,i.symm⟩

theorem values (x : N.point) (y : M.point) :
    (q.value C D g load (N.raw x) = some (M.raw y) ↔ N.rank x = M.rank y) ∧
    (r.value D C j read (M.raw y) = some (N.raw x) ↔ N.rank x = M.rank y) := by
  obtain ⟨t,e,i⟩ := p.from_left a b c d x
  obtain ⟨s,k,l⟩ := p.from_right a b c d y
  rw [e,k,Option.some.injEq,Option.some.injEq,i]
  exact ⟨⟨fun h => congrArg _ (M.inject h),fun h => congrArg _ (M.unique h)⟩,
    ⟨fun h => i.symm.trans ((congrArg _ (N.inject h).symm).trans l.symm),
      fun h => congrArg _ (N.unique (l.symm.trans (h.symm.trans i.symm)))⟩⟩
end Pair
end R5Z.Cantor.Queries
