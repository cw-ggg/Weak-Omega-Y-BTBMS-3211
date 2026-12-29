import R5TriAbsorbParent

namespace YNext.TreeBook.Push
open OmegaY
open Row (bump)

variable {F : Frame} {c x y z K l : ℕ} {a s t r v : Row}
local notation "G" => extend F c a l
local notation "M" => move F c a l
local notation "B" => Branch F c a

/-- `s` is an old address. Its last copy is `move`; only a split has another copy. -/
def child (F : Frame) (c : ℕ) (a : Row) (l x : ℕ) (s t : Row) : Prop :=
  t = move F c a l x s ∨ Branch F c a x ∧ s = a ∧ t = a

local notation "D" => child F c a l

theorem child.le (h : D x s t) : s ≤ t := by
  rcases h with rfl|⟨_,rfl,rfl⟩
  · exact weak ..
  exact le_rfl

theorem child.upper (h : D x s t) : t ≤ M x s := by
  rcases h with rfl|⟨_,rfl,rfl⟩
  · exact le_rfl
  exact weak ..

theorem child.ordered (p : D x s t) (q : D x r v) (u : s < r) : t < v := by
  rcases q with rfl|⟨_,rfl,rfl⟩
  · exact p.upper.trans_lt (mono _ _ _ _ _ u)
  exact p.upper.trans_lt ((before u).trans_lt u)

theorem child.leaf (h : D x s t) (e : In F x s) : In G x t := by
  rcases h with rfl|⟨b,_,rfl⟩
  · exact mapped e
  exact info.mpr (.inl ⟨b,rfl⟩)

theorem child.original (p : D x s t) (q : D x r t) : s = r :=
  le_antisymm (le_of_not_gt fun h => (q.ordered p h).false)
    (le_of_not_gt fun h => (p.ordered q h).false)

theorem child.fixed (n : ¬B x) : D x s t ↔ t = s := by
  simp [child,keep n,n]

variable (p : Push F K c a l)
include p

theorem child_cover (e : In G x t) : ∃ s, In F x s ∧ D x s t := by
  rcases info.mp e with ⟨b,rfl⟩|⟨s,h,rfl⟩
  · exact ⟨_,(p.valid b).2,.inr ⟨b,rfl,rfl⟩⟩
  exact ⟨_,h,.inl rfl⟩

/-- Exact incoming set on every copy, including the split root. -/
theorem child_arrow (h : D y s t) : (G).arrow t x y ↔ F.arrow s x y ∧ D x s t := by
  constructor
  · intro e
    by_cases q : t = a
    · subst t
      have cpy (z) : D z a a := by
        by_cases b : B z
        · exact .inr ⟨b,rfl,rfl⟩
        exact .inl (keep b).symm
      obtain rfl := h.original (cpy y)
      exact ⟨head e,cpy x⟩
    obtain ⟨r,w,f,g⟩ := p.real e q
    obtain rfl := h.original (.inl g)
    exact ⟨w,.inl f⟩
  rintro ⟨e,rfl|⟨_,rfl,rfl⟩⟩
  · exact longer e
  exact held e

theorem child_forward (e : F.arrow s x y) (h : D x s t) : D y s t := by
  by_cases q : s = a
  · subst s
    by_cases b : B x
    · have u := p.sends b e le_rfl
      simpa only [child,act b,act u,b,u] using h
    have ht := (child.fixed b).mp h
    subst t
    by_cases u : B y
    · exact .inr ⟨u,rfl,rfl⟩
    exact (child.fixed u).mpr rfl
  simpa [child,p.parallel e q,q] using h

theorem child_shared (e : F.arrow s x y) (q : c ≤ x) : D x s t ↔ D y s t := by
  refine ⟨p.child_forward e,fun h => ?_⟩
  by_cases v : s = a
  · subst s
    by_cases b : B y
    · have bx : B x := by
        rcases q.eq_or_lt with rfl|q
        · exact .inl rfl
        rcases b with rfl|b
        · exact (q.not_gt (p.base.shape e).1).elim
        exact .inr (p.base.common b e q (.prior le_rfl)).1
      simpa only [child,act bx,act b,bx,b] using h
    exact (child.fixed (fun bx => b (p.sends bx e le_rfl))).mpr ((child.fixed b).mp h)
  simpa [child,p.parallel e v,v] using h

/-- An earlier greatest source also sees the whole interval past the root. -/
theorem child_parent (q : c < y) (m : MaxIn F s x y) : D x s t ↔ D y s t := by
  rcases lt_or_ge x c with u|u
  · by_cases v : s = a
    · subst s
      have n : ¬B y := fun b => b.elim q.ne (fun e => u.not_ge (m.greatest e))
      exact (child.fixed (p.out u)).trans (child.fixed n).symm
    simp [child,p.parallel m.edge v,v]
  exact p.child_shared m.edge u

theorem child_max (q : c < y) (h : D y s t) : MaxIn G t x y ↔ MaxIn F s x y := by
  have keepMax {z} (m : MaxIn F s z y) : MaxIn G t z y :=
    ⟨(p.child_arrow h).mpr ⟨m.edge,(p.child_parent q m).mpr h⟩,
      fun _ e => m.greatest ((p.child_arrow h).mp e).1⟩
  refine ⟨fun m => ?_,keepMax⟩
  rcases p.base.toOrdered.parent_cases s y with n|⟨z,w⟩
  · exact (n _ ((p.child_arrow h).mp m.edge).1).elim
  exact (m.unique (keepMax w)).symm ▸ w

theorem child_no (q : c < y) (h : D y s t) : NoIn G t y ↔ NoIn F s y := by
  refine ⟨fun n => ?_,fun n x e => n x ((p.child_arrow h).mp e).1⟩
  rcases p.base.toOrdered.parent_cases s y with w|⟨x,m⟩
  · exact w
  exact (n x ((p.child_max q h).mpr m).edge).elim

theorem child_single (q : c < y) (n : NoIn F s y) (h : D y s t) : t = M y s := by
  rcases h with h|⟨b,rfl,rfl⟩
  · exact h
  exact (b.elim q.ne (n c)).elim

theorem root_arrow : (G).arrow t x c ↔ F.arrow t x c :=
  ⟨fun e => (p.frozen (p.shape e).1).mp e,fun e => (p.frozen (p.base.shape e).1).mpr e⟩

theorem root_new : NoIn G (bump a l) c := by
  intro x e
  have w := (p.base.shape (p.root_arrow.mp e)).2.2.2
  exact (Row.bump_strictMono_exponent a (Nat.lt_succ_self l)).not_ge
    (p.room.stop w (Row.lt_bump _ _))

end YNext.TreeBook.Push
