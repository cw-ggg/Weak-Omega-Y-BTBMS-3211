import R5ZHZYMOrder
/-! 仅要求 Layout.graph。在所有游标走完后仍可双向匹配下一步。 -/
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


def Spent (c : B.Occ → Block m b (O H)) (e : Cut c) :=
  letI := numOrder H
  ∀ x i, i < B.clear x → bareDue c i ≤ e

def Linked (c : B.Occ → Block m b (O H)) (d : C.Occ → Block n a (O H)) (e : Cut c) (f : Cut d) :=
  letI := numOrder H
  (e = first c ∧ f = first d) ∨ (Spent c e ∧ Spent d f) ∨
    ∃ x i, i < B.clear x ∧ ((e = bareDue c i ∧ f = bareDue d i) ∨
      (Adjacent e (bareDue c i) ∧ Adjacent f (bareDue d i)))

theorem linked_cases (l : e < middle c) (p : Linked c d e f) :
    Align c d e f ∨ Spent c e ∧ Spent d f := by
  rcases p with ⟨rfl,rfl⟩|s|⟨x,i,_,⟨rfl,rfl⟩|⟨v,w⟩⟩
  · exact .inl .init
  · exact .inr s
  · exact .inl (Align.dueAt ..)
  obtain ⟨u,t⟩ := Align.copy d l
  obtain rfl := predecessor_unique (t.adj (Align.dueAt ..) v) w
  exact .inl t

variable {A : OneY.PairPTO.ACA.Raw (Tests V)}
  (h : letI := numOrder H; KeyDecode.Numbers A)
  (same : B.clear = C.clear)

omit h in
theorem early_due {i : Num V} {x : Old V} (c : B.Occ → Block m b (O H)) (l : letI := numOrder H; i < B.clear x) :
    due c x i = bareDue c i := by
  letI := numOrder H
  exact dif_neg (fun p : B.active x i => p.1.not_gt l)

omit h in
theorem passed (c : B.Occ → Block m b (O H)) (i) (v : R5WChart.Longer H (bump H i)) (s : Bool)
    (bound : letI := numOrder H; ∀ x, B.clear x ≤ i) : Spent c (bare c _ v s) := by
  letI := numOrder H
  intro x j b
  have t := (cast_strict H) (b.trans_le (bound x))
  unfold bareDue
  split
  · apply le_of_lt
    apply (bare_lt ..).mpr
    left
    rw [bump_cast,bump_cast]
    exact R5WClock.next_strict H t
  exact bottom ..

include h same in
theorem Align.link (p : Align c d e f) : Linked c d e f := by
  letI := numOrder H
  cases p with
  | init => exact .inl ⟨rfl,rfl⟩
  | pair k l s =>
    obtain ⟨i,rfl⟩ := unbump h l
    by_cases b : ∃ x, i < B.clear x
    · obtain ⟨x,m⟩ := b
      refine .inr (.inr ⟨x,i,m,?_⟩)
      rw [bareDue,bareDue,dif_pos l,dif_pos l]
      cases s
      · exact .inr ⟨bare_pair ..,bare_pair ..⟩
      exact .inl ⟨rfl,rfl⟩
    have bound : ∀ x, B.clear x ≤ i := fun x => le_of_not_gt fun t => b ⟨x,t⟩
    exact .inr (.inl ⟨passed _ _ _ _ bound,passed _ _ _ _ (same ▸ bound)⟩)

include h same in
theorem Linked.advance (p : Linked c d e f) (l : t < middle c) (g : f < middle d) (s : Adjacent e t) :
    ∃ u, Adjacent f u ∧ u < middle d ∧ Linked c d t u := by
  rcases linked_cases (s.1.trans l) p with z|⟨a,b⟩
  · obtain ⟨u,r⟩ := Align.copy d l
    exact ⟨_,z.adj r s,r.flip.below,r.link h same⟩
  obtain ⟨u,v,w⟩ := following h g
  exact ⟨u,v,w,.inr (.inl ⟨fun x i k => (a x i k).trans s.1.le,fun x i k => (b x i k).trans v.1.le⟩)⟩

include same in
theorem Linked.cursor (L : Layout c) (J : Layout d) (r : Rising c) (s : Rising d)
    (p : Linked c d e f) (l : e < middle c) (g : f < middle d) : L.cut r e = J.cut s f := by
  letI := numOrder H
  funext x
  have eq (i) : i < L.cut r e x ↔ i < J.cut s f x := by
    rw [L.early r l.le,J.early s g.le,← same]
    refine and_congr_right fun m => ?_
    rcases linked_cases l p with z|⟨a,b⟩
    · rw [← not_lt,← not_lt (a := f)]
      exact not_congr (z.order (Align.dueAt ..))
    exact iff_of_true (a x i m) (b x i (same ▸ m))
  exact le_antisymm (le_of_not_gt fun v => ((eq _).mp v).false) (le_of_not_gt fun v => ((eq _).mpr v).false)
end
end R5ZHZYM
