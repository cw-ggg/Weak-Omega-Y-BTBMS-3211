import R5WMixedRowsCheck

/-! On a descending old input every pair of witnesses is covered by a word bound. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WMixedRows
open R5WCode R5WInternal R5WBlocks R5WHistory OneY.PairPTO.ACA Second Function
open OmegaY.PTO.Gap Thin Reduct BoundedDef HeadClock R5WDescent R5WRead HullTriangle
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section

section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

theorem first_ne {p : N → N → Prop} {x y : N} (h : ∀ a b, p a b → a ≠ b)
    (q : R5WInternal.First R p x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i,l,_,d⟩ := q
  exact h _ _ (d.resolve_left l.ne).2 rfl

theorem earlier_ne {x y : N} (e : Earlier R x y) : x ≠ y := by
  apply e (fun a b => a ≠ b) (fun a b => (a.eq b).neg)
  intro a _ b _ l
  refine first_ne R (fun _ _ => first_ne R ?_) l
  rintro i j h rfl
  exact h.elim (lt_irrefl _) (fun q => q.2 rfl)
end

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d : Num V → Num V}

theorem unbounded (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (x : Num V) : ∃ n, x ≤ d n := by
  let P := fun t => ∃ i, ∀ j, i < j → ¬ d j < t
  obtain ⟨g,read⟩ := of_old ad
  let Γ := up (up {nat (V := V)} (nat (V := V))) (nat (V := V))
  have ord (i j : Num V) : (letI := numOrder H; i < j) ↔ i < j :=
    (num_lt names i j).symm.trans (Iff.of_eq (congrFun (congrFun R.less i) j))
  have test : Def V {nat} P := by
    have a : Term {nat} (nat (V := V)) := .inl rfl
    have cmp : Def V Γ (fun z => z.1.2 < z.2) :=
      (Def.mem ((Term.snd _ _).fst _) (Term.snd _ _)).congr fun _ => ord _ _
    have j : Calc H Γ (fun z => d z.2) :=
      (Def.entry (Term.const g.val) ((Term.snd _ _).fst _) (Term.snd _ _)).congr fun z =>
        (read z.1.2 z.2).trans eq_comm
    have t : Calc H Γ (fun z => z.1.1) := Eval.number H ((a.fst _).fst _)
    have v : Def V Γ (fun z => d z.2 < z.1.1) := (Eval.num_lt j t).congr fun _ => ord _ _
    exact ((cmp.imp v.neg).all (numbers H)).ex (numbers H)
  have all : ∀ t, P t := by
    apply names.frame.induction P (test.reals H)
    intro t ih
    rcases R.cases_num t with e|⟨s,rfl⟩
    · exact ⟨R.zero,fun _ _ => not_lt.mpr (e ▸ zero_le R _)⟩
    obtain ⟨i,h⟩ := ih s ((num_lt names _ _).mpr ((ord _ _).mpr ((lt_next R).mpr le_rfl)))
    by_cases e : ∃ j, d j = s
    · obtain ⟨j,rfl⟩ := e
      refine ⟨max i j,fun k l v => ?_⟩
      have eq := le_antisymm ((lt_next R).mp v) (not_lt.mp (h k ((max_lt_iff.mp l).1)))
      exact earlier_ne R (fall j k ((max_lt_iff.mp l).2)) eq
    exact ⟨i,fun j l v => e ⟨j,le_antisymm ((lt_next R).mp v) (not_lt.mp (h j l))⟩⟩
  obtain ⟨i,v⟩ := all x
  exact ⟨R.S i,not_lt.mp (v _ ((lt_next R).mpr le_rfl))⟩
end
end R5WMixedRows
