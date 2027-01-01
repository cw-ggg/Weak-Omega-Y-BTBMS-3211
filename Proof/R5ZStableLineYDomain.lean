import R5ZStableLineYFlat
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

variable {xs pre : List ℕ}

structure Descending (xs : List ℕ) : Prop where
  positive : ∀ x ∈ xs, 7 < x
  ordered : xs.Pairwise (· ≥ ·)

theorem Descending.tail (a : Descending (x::xs)) : Descending xs :=
  ⟨fun _ h => a.positive _ (.tail _ h),a.ordered.tail⟩

theorem Descending.good (a : Descending xs) (c : Outer.Y.State)
    (e : ∀ x ∈ xs, Outer.Y.owner x c.rev = 4) : Outer.Y.good c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    have g := a.positive x (.head _)
    have k : Outer.Y.delta c x = 0 ∨ Outer.Y.delta c x = x - 4 := by
      rw [Outer.Y.delta,e _ (.head _)];split <;> simp
    rw [Outer.Y.good]
    refine ⟨g,by omega,by omega,ih a.tail _ ?_⟩
    intro z m
    change Outer.Y.owner z (x :: c.rev) = 4
    rw [Outer.Y.owner_cons,if_neg (not_lt_of_ge ((List.pairwise_cons.mp a.ordered).1 _ m)),e _ (.tail _ m)]

theorem Descending.no_names (a : Descending xs)
    (e : ∀ x ∈ xs, owner pre x = some 4) : values (sweep false xs.length pre xs) = [] := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have g := a.positive x (.head _)
    have k := ih a.tail (pre:=pre ++ [x]) (by
      intro z m
      have q := not_lt_of_ge ((List.pairwise_cons.mp a.ordered).1 _ m)
      rw [owner,List.reverse_append,List.find?_append]
      simp [q,show pre.reverse.find? (· < z) = some 4 from e _ (.tail _ m)])
    rw [List.length_cons,sweep_cons,e _ (.head _)]
    simp only [if_neg (by change ¬x ≤ 5;omega : ¬x ≤ R5ZZoneYRun.limit false 4)]
    exact k

theorem at_offset (h : s.val = fullHead (4::xs)) : num s.val (x+3) = num xs x := by
  rw [h];rfl

theorem width (h : s.val = fullHead (4::xs)) : len s = xs.length + 3 := by
  rw [len,h];rfl

theorem Descending.flat (a : Descending xs) (h : s.val = fullHead (4::xs)) : Flat s := by
  have b := width h
  refine ⟨input_raw h ⟨xs,rfl,fun x m => lt_trans (by decide) (a.positive _ m)⟩,?_,?_⟩
  · intro i l u
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm,at_offset h,num,List.getElem?_eq_getElem (by omega)]
    exact a.positive _ (List.getElem_mem _)
  intro i j l t v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (l.trans t)
  rw [Nat.add_comm 3 k,Nat.add_comm 3 m,at_offset h,at_offset h,num,num,
    List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)]
  exact List.pairwise_iff_getElem.mp a.ordered k m (by omega) (by omega) (by omega)

theorem Descending.names (a : Descending xs) : R5ZZoneYRun.names (4::xs) = [] := by
  rw [R5ZZoneYRun.names,at_four]
  apply a.no_names
  intro x m
  have q : 4 < x := lt_trans (by decide) (a.positive _ m)
  simp [owner,q]

theorem Descending.domain (a : Descending xs) (n : xs ≠ []) :
    yFace.Fin (4::xs) ∧ stable (4::xs) = true := by
  have sh : Letter.Double (4::xs) := ⟨_,rfl,fun x m => lt_trans (by decide) (a.positive _ m)⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  have m : RealHead (4::xs) := ⟨⟨sh,s,e,(a.flat e).inside⟩,_,rfl,fun _ t => lt_trans (by decide) (a.positive _ t)⟩
  refine ⟨⟨m,?_⟩,(candidate m).mpr ⟨n,a.good _ ?_⟩⟩
  · intro z t
    change z ∈ supportLeaves (4::xs) at t
    rw [supportLeaves,a.names] at t;contradiction
  intro z t
  have q : 4 < z := lt_trans (by decide) (a.positive _ t)
  simp [Outer.Y.initial,Outer.Y.owner_cons,q]
end R5ZStableLineY
