import R5TriSpliceParent
import R5TriFrameBase

namespace R5TriSplice
open OmegaY YNext YNext.TreeBook R5TriFrame IBLP IBLP.WF030 IBLP.Shift
noncomputable section

variable {F G H : Frame} {M N : Marks} {f : ℕ → ℕ} {K c u x y z d : ℕ} {s t b : Row}
  {X : Diagram} {r : Line}

def pull (N : Marks) (f : ℕ → ℕ) : Marks :=
  ⟨N.A ∘ f, N.B ∘ f, N.starA ∘ f, N.starB ∘ f⟩

/-- The copy of all columns through y. Incoming arrows are handled separately. -/
structure Copy (F G : Frame) (M N : Marks) (f : ℕ → ℕ) (y : ℕ) : Prop where
  mono : StrictMono f
  lim : G.limit = F.limit
  leaves : ∀ x, x ≤ y → G.leaves (f x) = F.leaves x
  A : ∀ x, x ≤ y → N.A (f x) = M.A x
  B : ∀ x, x ≤ y → N.B (f x) = M.B x
  sa : ∀ x, x ≤ y → N.starA (f x) = M.starA x
  sb : ∀ x, x ≤ y → N.starB (f x) = M.starB x

namespace Copy
variable (h : Copy F G M N f y)
include h

theorem smaller (p : x ≤ y) : Copy F G M N f x :=
  ⟨h.mono,h.lim,fun z l => h.leaves z (l.trans p),fun z l => h.A z (l.trans p),
    fun z l => h.B z (l.trans p),fun z l => h.sa z (l.trans p),fun z l => h.sb z (l.trans p)⟩

theorem prior (p : x ≤ y) (s : Row) : N.prior G (f x) s = M.prior F x s := by
  unfold Marks.prior prev
  rw [h.B x p,h.leaves x p]

theorem mem (p : x ≤ y) : In G (f x) s ↔ In F x s := by
  rw [In,In,h.leaves x p]

theorem calm (q : Calm F M y r) : Calm G N (f y) r := by
  rcases q with q|⟨x,l,v⟩
  · exact .inl q
  refine .inr ⟨f x,h.mono l,?_⟩
  rw [h.sa _ l.le,h.A _ l.le]
  exact v.imp_right fun ⟨s,m,e⟩ => ⟨s,m.imp (h.mem l.le).mpr (fun e => e.trans h.lim.symm),e⟩

theorem pair (q : PairAt F X M y s) : PairAt G X N (f y) s := by
  constructor
  · rw [h.prior le_rfl,h.A y le_rfl]; exact q.first
  · rw [h.A y le_rfl,h.B y le_rfl]; exact q.second
  rw [h.A y le_rfl]; exact h.calm q.calm

/-- The target need only agree up to s, allowing the low part of the seam. -/
theorem cellsTo {z w : ℕ} (q : Cells F M x z s r) (l : x ≤ y)
    (a : ∀ t, In F x t → t < s → N.A w t = M.A z t)
    (p : ∀ t, In F x t → t ≤ s → N.prior G w t = M.prior F z t) :
    Cells G N (f x) w s r := by
  refine ⟨q.large,?_,?_,?_⟩
  · rw [h.B x l]; exact q.head
  · intro t v m
    have i := (h.mem l).mp v
    rw [h.prior l,h.A x l,p t i m]
    exact q.left t i m
  intro t v m
  have i := (h.mem l).mp v
  rw [h.A x l,h.B x l,a t i m]
  exact q.right t i m

theorem straightTo {z w : ℕ} (l : x ≤ y)
    (i : In F x s) (a : ∀ t, In F x t → t ≤ s → N.A w t = M.A z t) (e : N.B w s = M.B z s)
    (p : ∀ t, t ≤ s → N.prior G w t = M.prior F z t)
    (q : StraightA F M x z s (line X (M.A z s)) ∧
        StraightB F M x z s (line X (M.B z s))) :
    StraightA G N (f x) w s (line X (N.A w s)) ∧
      StraightB G N (f x) w s (line X (N.B w s)) := by
  rw [a s i le_rfl,e]
  have cells {r} (v : Cells F M x z s r) :=
    h.cellsTo v l (fun t m k => a t m k.le) (fun t _ => p t)
  refine ⟨⟨cells q.1.toCells,?_,?_⟩,⟨cells q.2.toCells,?_,?_,?_⟩⟩
  · rw [h.A _ l]; exact q.1.pivot
  · rw [h.B _ l]; exact q.1.center
  · rw [h.A _ l,h.B _ l,a s i le_rfl]; exact q.2.last
  · rw [h.B _ l]; exact q.2.pivot
  intro d v
  rw [h.A _ l]
  exact q.2.center d (Align.adj_of (h.leaves _ l).symm h.lim.symm v)

theorem leaf (o : F.Ordered) (q : Leaf F X M y s)
    (parent : ∀ z, MaxIn G s z (f y) → ∃ x, z = f x ∧ MaxIn F s x y)
    (none : NoIn G s (f y) → NoIn F s y) : Leaf G X N (f y) s := by
  refine ⟨h.pair q.pair,?_,?_,?_⟩
  · intro z m
    obtain ⟨x,rfl,n⟩ := parent z m
    exact h.straightTo (o.shape n.edge).1.le (o.shape n.edge).2.2.1 (fun _ _ _ => by rw [h.A y le_rfl])
      (by rw [h.B y le_rfl]) (fun _ _ => h.prior le_rfl _) (q.parent x n)
  · intro n
    rw [h.B _ le_rfl]; exact h.calm (q.root (none n))
  intro n a d e p j v
  rw [h.prior le_rfl,h.A _ le_rfl,h.B _ le_rfl]
  exact q.fan (none n) a d e p j (Align.adj_of (h.leaves _ le_rfl).symm h.lim.symm v)

theorem boundary (q : Boundary K F X M y) : Boundary K G X N (f y) := by
  constructor
  · rw [h.lim]; exact h.pair q.pair
  rcases q.extra with v|⟨x,l,v⟩
  · left
    dsimp only
    rw [h.lim,h.prior le_rfl,h.A _ le_rfl,h.B _ le_rfl,h.sa _ le_rfl]
    exact v
  right
  refine ⟨f x,h.mono l,?_⟩
  dsimp only
  rw [h.lim,h.prior le_rfl,h.prior l.le,h.A _ le_rfl,h.B _ le_rfl,h.A _ l.le,h.B _ l.le]
  exact v

theorem star (q : Star F X M y) : Star G X N (f y) := by
  constructor
  · rw [h.lim,h.B _ le_rfl,h.sa _ le_rfl]; exact q.first
  · rw [h.sa _ le_rfl,h.sb _ le_rfl]; exact q.second
  · rw [h.sa _ le_rfl]; exact h.calm q.calm
  rcases q.extra with v|⟨x,l,v⟩
  · left
    dsimp only
    rw [h.lim,h.B _ le_rfl,h.sa _ le_rfl,h.sb _ le_rfl]
    exact v
  right
  refine ⟨f x,h.mono l,?_⟩
  dsimp only
  rw [h.lim,h.B _ le_rfl,h.B _ l.le,h.sa _ le_rfl,h.sa _ l.le,h.sb _ le_rfl,h.sb _ l.le]
  exact v

end Copy

section Right
variable (P : Align F H K c u b b)
local notation "D" => paste F H c u b
local notation "f₀" => OmegaY.PTO.old c u
include P

theorem right_copy (N : Marks) (y : ℕ) : Copy H D (pull N f₀) N f₀ y :=
  ⟨OmegaY.PTO.old_strict c u,P.edit.carry.limit.symm,fun x _ => P.right_leaf x,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem root_incoming : H.arrow s x c ↔ F.arrow s x c := by
  rcases lt_or_ge x c with l|l
  · exact P.edit.earlier l
  exact iff_of_false (fun e => l.not_gt (P.edit.carry.target.shape e).1)
    (fun e => l.not_gt (P.orig.shape e).1)

theorem right_leaf (l : c ≤ y) (cut : y = c → b ≤ s)
    (q : Leaf H X (pull N f₀) y s) : Leaf D X N (f₀ y) s := by
  apply (right_copy P N y).leaf P.edit.carry.target.toOrdered q
  · intro z e
    rcases l.eq_or_lt with rfl|l
    · rw [OmegaY.PTO.old_cut P.cu] at e
      have h := (P.splice_high_max (cut rfl)).mp e
      exact ⟨z,(OmegaY.PTO.old_lt (P.orig.shape h.edge).1).symm,
        (MaxIn.congr fun _ => root_incoming P).mpr h⟩
    exact P.splice_right_cases l e
  intro e
  rcases l.eq_or_lt with rfl|l
  · rw [OmegaY.PTO.old_cut P.cu] at e
    exact (NoIn.congr fun _ => root_incoming P).mpr ((P.splice_high_none (cut rfl)).mp e)
  exact (P.splice_right_none l).mp e

end Right
end
end R5TriSplice
