import R5ZFeeStarBalance
import R5ZFeeDue
/-! 对实际结余投影，保留纯件并同步移动本名截止。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee
open OneY.Normalization (push)
variable {α β : Type} [LinearOrder α] [LinearOrder β] {f : α → β}

theorem list_strict (s : StrictMono f) : StrictMono (List.map f) := by
  intro X Y u
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => exact (lt_irrefl _ u).elim
    | cons => exact List.Lex.nil
  | cons a X ih =>
    cases Y with
    | nil => exact (List.not_lt_nil _ u).elim
    | cons b Y =>
      rcases List.cons_lt_cons_iff.mp u with l|⟨rfl,l⟩
      · exact List.Lex.rel (s l)
      exact List.Lex.cons (ih l)

variable [OrderBot α] [OrderBot β]
structure Relabel (f : α → β) : Prop where
  strict : StrictMono f
  zero : f ⊥ = ⊥

namespace Relabel
variable (s : Relabel f) (q d : ℕ)
include s

theorem pure (i : ℕ) : letter f (pureFee i) = pureFee i := by simp [letter,pureFee,s.zero]

theorem hits (K : α) (a : Letter α) : hit (f K) (letter f a) ↔ hit K a := s.strict.le_iff_le

theorem above (K : α) (a : Letter α) : up (f K) (letter f a) = letter f (up K a) := by
  by_cases h : hit K a
  · rw [up,if_pos ((s.hits _ _).mpr h),up,if_pos h,s.pure];rfl
  rw [up,if_neg (mt (s.hits _ _).mp h),up,if_neg h]

theorem cut (K : α) (X : List (Slot α)) : cutTail (f K) (X.map (shift q d f)) =
    (cutTail K X).map (shift q d f) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have t : bill (f K) (shift q d f a) = shift q d f (bill K a) := by
      simp only [bill,shift,mark,ofLex_toLex,s.above]
    rw [List.map_cons,cutTail,cutTail,List.map_cons,t]
    have v : hit (f K) (ofLex (shift q d f a)).2 ↔ hit K (ofLex a).2 := s.hits K _
    by_cases e : hit K (ofLex a).2
    · rw [if_pos (v.mpr e),if_pos e];rfl
    rw [if_neg (mt v.mp e),if_neg e,ih]

theorem mid (K : α) (m : ℕ) (X : List (Letter α)) (D : List (Slot α)) :
    middle (f K) (push q d m) (X.map (letter f)) (D.map (shift q d f)) =
      (middle K m X D).map (shift q d f) := by
  cases X with
  | nil => rfl
  | cons a X =>
    have zero : (ofLex (letter f a)).2 = ⊥ ↔ (ofLex a).2 = ⊥ := by
      change f (ofLex a).2 = ⊥ ↔ _
      rw [← s.zero,s.strict.injective.eq_iff]
    rw [List.map_cons,middle,middle]
    simp only [List.map_eq_nil_iff,s.hits,zero]
    split
    · rw [s.cut,List.map_cons];rfl
    simp only [List.map_cons,List.map_nil,shift,mark,ofLex_toLex,s.pure];rfl

theorem projection (K : α) (P Q : List (Letter α)) (k m : ℕ) (D : List (Slot α)) :
    project (f K) (P.map (letter f)) k (push q d m) (Q.map (letter f)) (D.map (shift q d f)) =
      (project K P k m Q D).map (shift q d f) := by
  have t := list_strict (letter_strict s.strict)
  have e : credit (P.map (letter f)) [pureFee k] = (credit P [pureFee k]).map (letter f) := by
    rw [← map_credit (letter_strict s.strict),List.map_cons,List.map_nil,s.pure]
  simp only [project,e,t.lt_iff_lt,t.le_iff_le,map_debit (letter_strict s.strict),s.mid]
  split_ifs <;> simp [shift,mark,s.pure]

end Relabel

def data (q d : ℕ) (f : α → β) (a : Advance α) : Advance β :=
  ⟨a.prior.map (letter f),a.incoming.map (letter f),a.later.map (shift q d f)⟩

theorem due (s : Relabel f) (q d : ℕ) (a : Advance α) (K : α) (m k : ℕ) :
    (data q d f a).due (f K) (push q d m) k = (a.due K m k).map (shift q d f) :=
  s.projection q d K a.prior a.incoming k m a.later
end R5Z.Failure.FeeStar
