import R5ZHZYMBase
/-! 对齐两种定价以前的物理位置。全部长度取模型内部自然数。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5ZHZYM
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WRegister R5WFreeze R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYFront R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover.Price.Shape
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {m b n a : ℕ} {B C : R5WChart.Rows H} {c : B.Occ → Block m b (O H)}
  {d : C.Occ → Block n a (O H)} {e t : Cut c} {f u : Cut d}

inductive Align (c : B.Occ → Block m b (O H)) (d : C.Occ → Block n a (O H)) : Cut c → Cut d → Prop
  | init : Align c d (first c) (first d)
  | pair (k h s) : Align c d (bare c k h s) (bare d k h s)

namespace Align

theorem flip (p : Align c d e f) : Align d c f e := by cases p <;> constructor

theorem below (p : Align c d e f) : e < middle c := by
  cases p
  · exact fm _
  exact high_bare ..

theorem order (p : Align c d e f) (q : Align c d t u) : e < t ↔ f < u := by
  cases p <;> cases q
  · simp
  · exact iff_of_true (low_bare ..) (low_bare ..)
  · exact iff_of_false (low_bare ..).not_gt (low_bare ..).not_gt
  rw [bare_lt,bare_lt]

theorem copy (d : C.Occ → Block n a (O H)) (l : e < middle c) : ∃ f, Align c d e f := by
  rcases cases_cut _ e with rfl|⟨k,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact ⟨_,.init⟩
  · exact ⟨_,.pair ..⟩
  · exact l.false.elim
  · exact (l.asymm (low_paid ..)).elim
  exact (l.asymm (ml _)).elim

theorem dueAt (c : B.Occ → Block m b (O H)) (d : C.Occ → Block n a (O H)) (i : Num V) :
    Align c d (bareDue c i) (bareDue d i) := by
  unfold bareDue
  split
  · exact .pair ..
  exact .init

theorem adj (p : Align c d e f) (q : Align c d t u) (h : Adjacent e t) : Adjacent f u := by
  refine ⟨(p.order q).mp h.1,fun y l => ?_⟩
  obtain ⟨x,r⟩ := copy c (l.trans q.flip.below)
  exact le_of_not_gt (fun v => (h.2 _ ((r.order q.flip).mp l)).not_gt ((p.flip.order r).mp v))

theorem same (p : Align c d e f) (q : Align c d e u) : f = u :=
  le_antisymm (le_of_not_gt fun l => ((q.order p).mpr l).false)
    (le_of_not_gt fun l => ((p.order q).mpr l).false)

end Align

theorem predecessor_unique {E : Type} [LinearOrder E] {x y z : E}
    (p : Adjacent x z) (q : Adjacent y z) : x = y := le_antisymm (q.2 _ p.1) (p.2 _ q.1)

variable {A : OneY.PairPTO.ACA.Raw (Tests V)}
  (h : letI := numOrder H; KeyDecode.Numbers A)
include h

theorem bump_eq (i : Num V) : bump H i = A.S i := by
  letI := numOrder H
  have t (j) : j < bump H i ↔ j < A.S i := by
    rw [← (cast_strict H).lt_iff_lt,bump_cast,lt_next_iff,(cast_strict H).le_iff_le,h.lt_succ]
  exact le_antisymm (le_of_not_gt fun l => ((t _).mp l).false) (le_of_not_gt fun l => ((t _).mpr l).false)

theorem unbump {i : Num V} (l : R5WChart.Longer H i) : ∃ j, bump H j = i := by
  letI := numOrder H
  rcases h.pred i with rfl|⟨j,rfl⟩
  · exact (h.zero _ ((h.agree _ _).mpr ((cast_strict H).lt_iff_lt.mp l))).elim
  exact ⟨j,bump_eq h j⟩

omit h in
theorem left_prev (c : B.Occ → Block m b (O H)) (i : Num V)
    (l : R5WChart.Longer H (bump H (bump H i))) :
    Adjacent (bareDue c i) (bare c _ l false) := by
  letI := numOrder H
  have lt : HeadClock.cast H (bump H i) < HeadClock.cast H (bump H (bump H i)) := by
    rw [bump_cast H (bump H i)];exact lt_next H _
  constructor
  · unfold bareDue
    split
    · exact (bare_lt ..).mpr (.inl lt)
    exact low_bare ..
  intro t m
  rcases cases_cut _ t with rfl|⟨j,g,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact bottom ..
  · have v := ((bare_lt ..).mp m).resolve_right fun z => (Bool.false_le _).not_gt z.2
    rw [bump_cast H (bump H i),lt_next_iff] at v
    rw [bareDue,dif_pos (show R5WChart.Longer H (bump H i) from g.trans_le v)]
    rcases v.eq_or_lt with r|r
    · obtain rfl := (cast_strict H).injective r
      cases s
      · exact (bare_pair ..).1.le
      exact le_rfl
    exact ((bare_lt ..).mpr (.inl r)).le
  · exact (m.asymm (high_bare ..)).elim
  · exact (m.asymm ((high_bare ..).trans (low_paid ..))).elim
  exact (m.asymm ((high_bare ..).trans (ml _))).elim

theorem previous (l : e < middle c) (n : e ≠ first c) : ∃ t, Adjacent t e := by
  rcases cases_cut _ e with rfl|⟨k,g,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · exact (n rfl).elim
  · cases s
    · obtain ⟨j,rfl⟩ := unbump h g
      letI := numOrder H
      have a : num H 0 < j := by
        change HeadClock.cast H (bump H (num H 0)) < _ at g
        rw [bump_cast,bump_cast,(R5WClock.next_strict H).lt_iff_lt] at g
        exact (cast_strict H).lt_iff_lt.mp g
      rcases h.pred j with rfl|⟨i,b⟩
      · exact (h.zero _ ((h.agree _ _).mpr a)).elim
      obtain rfl := (bump_eq h i).trans b
      exact ⟨_,left_prev c i g⟩
    exact ⟨_,bare_pair ..⟩
  · exact l.false.elim
  · exact (l.asymm (low_paid ..)).elim
  exact (l.asymm (ml _)).elim

theorem following (l : e < middle c) : ∃ t, Adjacent e t ∧ t < middle c := by
  letI := numOrder H
  have right (i : Num V) : ∃ t, Adjacent (bareDue c i) t ∧ t < middle c := by
    have p : R5WChart.Longer H (bump H (bump H i)) := by
      change HeadClock.cast H (bump H (num H 0)) < _
      rw [bump_cast,bump_cast,(R5WClock.next_strict H).lt_iff_lt,bump_cast,lt_next_iff]
      exact le_of_not_gt fun t => (PacketTower.zero H).choose_spec.2 i.val t
    exact ⟨_,left_prev _ _ p,high_bare ..⟩
  rcases cases_cut _ e with rfl|⟨k,g,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · have t := right (num H 0)
    rw [bareDue,dif_neg (show ¬R5WChart.Longer H (bump H (num H 0)) from lt_irrefl _)] at t
    exact t
  · cases s
    · exact ⟨_,bare_pair ..,high_bare ..⟩
    obtain ⟨j,rfl⟩ := unbump h g
    have t := right j
    rw [bareDue,dif_pos g] at t
    exact t
  · exact l.false.elim
  · exact (l.asymm (low_paid ..)).elim
  exact (l.asymm (ml _)).elim
end
end R5ZHZYM
