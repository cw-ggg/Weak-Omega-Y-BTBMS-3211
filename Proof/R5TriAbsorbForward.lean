import R5TriAbsorbSegments

namespace YNext.TreeBook
open OmegaY
open Row (bump)
open scoped Classical
noncomputable section
variable {F G H : Frame} {c x y K l u d : ℕ} {a b s t r v : Row}

namespace Push
local notation "M" => move F c a l
local notation "D" => child F c a l

def front (F : Frame) (c : ℕ) (a : Row) (l x : ℕ) (s : Row) :=
  if s = a then a else move F c a l x s

local notation "L" => front F c a l

theorem child_front (x s) : D x s (L x s) := by
  unfold front
  split
  · subst s
    by_cases b : Branch F c a x
    · exact .inr ⟨b,rfl,rfl⟩
    exact .inl (keep b).symm
  exact .inl rfl

theorem front_lower (h : D x s t) : L x s ≤ t := by
  by_cases q : s = a
  · rw [front,if_pos q,←q]; exact h.le
  rw [front,if_neg q, h.resolve_right (fun e => q e.2.1)]

variable (p : Push F K c a l)
include p

theorem front_next (e : Adj F x s d) : L x (bump s d) = bump (M x s) d := by
  by_cases h : Branch F c a x
  · rcases lt_or_ge s a with v|v
    · rw [before v]
      rcases (e.stop (p.valid h).2 v).lt_or_eq with q|q
      · rw [front,if_neg q.ne,before q]
      rw [q,front,if_pos rfl]
    rw [front,if_neg (v.trans_lt (Row.lt_bump _ _)).ne',new_bump v]
  rw [keep h,front,keep h]
  split
  · exact (by symm; assumption)
  rfl

def segments : Segments F (extend F c a l) c where
  orig := p.base.toOrdered
  post := p.ordered
  child := D
  first := L
  last := M
  start := child_front
  finish _ _ := .inl rfl
  later := fun _ _ _ h => h.le
  bounds := fun _ _ _ h => ⟨front_lower h,h.upper⟩
  strict := fun _ _ _ _ _ h k => h.ordered k
  leaf := fun _ _ _ e h => h.leaf e
  cover := fun _ _ => p.child_cover
  frozen := fun _ _ _ q => (child.fixed (p.out q)).mp
  root := by
    intro s e
    unfold front
    split
    · exact (by symm; assumption)
    · exact p.source_fixed e (by assumption)
  send := by
    intro x y s t e h
    have k := p.child_forward e h
    exact ⟨k,(p.child_arrow k).mpr ⟨e,h⟩⟩
  pull := fun _ _ _ _ h => (p.child_arrow h).mp
  shared := fun _ _ _ _ q e => (p.child_shared e q).mpr
  parent := fun _ _ _ _ q m => (p.child_parent q m).mpr
  single := fun _ _ _ => p.child_single
  next := fun _ _ _ e => ⟨p.adjacent e,p.front_next e⟩
  limit := rfl
  top x := by
    have h := (Row.lt_bump a (l+1)).trans_le p.cap
    rw [front,if_neg h.ne',unchanged p.cap]

end Push

/-- Construct the partition from the actual scan, without needing to recover
    the list of roots from the less restrictive `Edits` witness. -/
theorem Forward.segments (h : Forward F K c u H a) (o : F.Ordered) :
    Nonempty (Segments F H c) := by
  induction h with
  | begin => exact ⟨.refl o c⟩
  | pass _ _ _ ih => exact ih
  | add _ _ _ p ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.trans p.segments⟩

end
end YNext.TreeBook
