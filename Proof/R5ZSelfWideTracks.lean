import R5ZSelfWideDigits
/-! 同一组标签处理所有周期及其内部全部合法输出，包括同输出异验史。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSelfWide
open R5ZSelfReverse (Ticket screen pick slim Tracks Tag allowed down)
open R5ZSelfPeak (row)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5ZFullPairRank.Height (relation)
open OneY.Normalization (rank)
open OneY.Numeric (ExpansionPath)
open Ordinal
noncomputable section
variable {n m d j : ℕ}

def member (n d m : ℕ) (x : Cut) : Prop :=
  (post (n+2) m).val.val ≤ x.val.val ∧ x.val.val < upperWord (n+2) d m

theorem member_iff (x : Cut) : member n d m x ↔ R (post (n+2) m) ≤ R x ∧
    R x < R (post (n+2) m) + span (n+2) d (R (step m)) := by
  have e : (top n d m).val.val = upperWord (n+2) d m := (upper_ready n d m).choose_spec.1
  rw [member,←e,←top_rank,←not_lt,←R5TriProbe.compare,←R5TriProbe.compare,not_lt]

abbrev Record (n d : ℕ) := {i : Ticket (n+2) // ∃ m, member n d m (pick i)}

def earlier (n d : ℕ) (i l : Record n d) := relation (screen (n+2)).order i.val l.val

def index (i : Record n d) := i.property.choose

def delta (i : Record n d) := R (pick i.val) - R (post (n+2) (index i))

def stamp (i : Record n d) := ω * delta i + (i.val.val : O)

theorem paid (i : Record n d) : R (post (n+2) (index i)) + delta i = R (pick i.val) ∧
    stamp i < span (n+2) d (R (step (index i))) := by
  have f := (member_iff _).mp i.property.choose_spec
  have e := Ordinal.add_sub_cancel_of_le f.1
  exact ⟨e,stamped_any (step_fixed _) ((add_lt_add_iff_left _).mp (e.trans_lt f.2)) _⟩

theorem advance {i l : Record n d} (h : earlier n d i l) :
    index i < index l ∨ index i = index l ∧ stamp i < stamp l := by
  have a := (R5ZSelfReverse.earlier_iff _ _).mp h
  rcases lt_trichotomy (index i) (index l) with u|u|u
  · exact .inl u
  · refine .inr ⟨u,?_⟩
    rcases a with a|⟨e,b⟩
    · rw [←(paid i).1,←(paid l).1,u,add_lt_add_iff_left] at a
      apply lt_of_lt_of_le (add_lt_add_right (natCast_lt_omega0 _) _)
      rw [←Ordinal.mul_succ]
      exact (mul_le_mul_right (Order.succ_le_of_lt a) _).trans (self_le_add_right _ _)
    rw [stamp,stamp,delta,delta,u,e];exact add_lt_add_right (Nat.cast_lt.mpr b) _
  have r := ((member_iff _).mp l.property.choose_spec).2
  rw [←top_rank] at r
  have f := ((r.trans (top_lt _ _ _)).trans_le (post_inc _ |>.monotone u)).trans_le
    ((member_iff _).mp i.property.choose_spec).1
  exact (f.not_ge (a.elim LT.lt.le (fun p => le_of_eq (congrArg R p.1)))).elim

structure Labels (i : Record n d) (j : ℕ) where
  head : ZeroY.Expr
  path : ExpansionPath (row j) head
  proper : rank head < rank (row j)
  old : Fin d → Cut
  small : ∀ a, R (old a) < A (n+2)
  digit : O
  size : digit < R (step (index i))
  cost : rank head = R (step (index i)) + digit
  text : stamp i = value (n+2) d digit old

def label (hj : 1 ≤ j) (i : Record n d) : Labels i j := Classical.choice (by
  obtain ⟨t,x,p,q,e⟩ := represent (paid i).2
  obtain ⟨w,a,b,c⟩ := pay hj p
  exact ⟨⟨w,a,c,x,q,t,p,b,e⟩⟩)

theorem compare {i l : Record n d} (f : Labels i j) (g : Labels l j) (h : earlier n d i l) :
    rank f.head < rank g.head ∨ ∃ a, R (f.old a) < R (g.old a) := by
  rw [f.cost,g.cost]
  rcases advance h with u|⟨u,v⟩
  · have a := step_inc u
    exact .inl ((add_small (step_fixed _) a (f.size.trans a)).trans_le (self_le_add_right _ _))
  rw [u,add_lt_add_iff_left]
  by_contra! bad
  rw [f.text,g.text] at v
  exact v.not_ge (monotone _ bad.1 bad.2)

def tags {i : Record n d} (f : Labels i j) : Fin (d+1) → Tag :=
  Fin.cons (.inr f.head) (fun a => .inl (f.old a))

theorem route (n d : ℕ) (hj : 1 ≤ j) : Tracks (earlier n d) (n+2) (row j) := by
  refine ⟨d+1,fun i => tags (label hj i),?_,?_⟩
  · intro i a
    cases a using Fin.cases with
    | zero => simp only [tags,Fin.cons_zero];exact (label hj i).path
    | succ a => simp only [tags,Fin.cons_succ];exact (R5TriProbe.compare _ _).mp ((label hj i).small a)
  intro i l h
  rcases compare (label hj i) (label hj l) h with v|⟨a,v⟩
  · refine ⟨0,?_⟩
    simp only [tags,Fin.cons_zero]
    exact (OneY.Normalization.Machine.normalizeLarge_lt _ _).mpr v
  refine ⟨a.succ,?_⟩
  simp only [tags,Fin.cons_succ]
  exact (R5TriProbe.compare _ _).mp v
end
end R5ZSelfWide
