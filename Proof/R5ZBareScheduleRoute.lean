import R5ZBareScheduleInsert
import R5ZBareReverse
/-! 只应答仍在指定尾区间内的普通孩子。允许选择覆盖它的较大前驱，
只准备不删列时按严格下降的普通标记收费。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock Ordinal
open R5WReselectReview (Cut)
open R5PointAnchor (child code)
noncomputable section
abbrev Board := ℕ × Scores
variable {a b : Board} {x y z u B : Cut}
local notation "ρ" => R5TriProbe.R

def Down (b a : Board) (u z : Cut) := R 2 b a ∨
  (∃ f, Scores.Prepare 2 a.1 a.2 b.1 b.2 f) ∧ u.val.val < z.val.val

structure Route (B : Cut) where
  runs : Cut → Board → Cut → Prop
  tie : ∀ ⦃x a z⦄, runs x a z → z.val.val < B.val.val
  answer : ∀ ⦃x a z⦄, runs x a z → code x ≠ .nil → ∀ k, B.val.val ≤ (child x k).val.val →
    ∃ (y : Cut) (b : Board) (u : Cut), (child x k).val.val ≤ y.val.val ∧ y.val.val < x.val.val ∧ runs y b u ∧ Down b a u z

theorem prepared (h : Acc (R 2) a) (p : ∃ f, Scores.Prepare 2 a.1 a.2 b.1 b.2 f) :
    ∃ t : Acc (R 2) b, t.rank ≤ h.rank := by
  obtain ⟨f,q⟩ := p
  have d : ∀ c, R 2 c b → R 2 c a := fun _ l => q.before_round l
  have e : Acc (R 2) b := Acc.intro _ (fun c l => h.inv (d c l))
  refine ⟨e,?_⟩
  rw [Acc.rank_eq,Ordinal.iSup_le_iff]
  rintro ⟨c,l⟩
  exact Order.succ_le_iff.mpr (h.rank_lt_of_rel (d c l))

def fare (B : Cut) (h : Acc (R 2) a) (z : Cut) := ρ B * h.rank + ρ z

theorem Down.less (d : Down b a u z) (h : Acc (R 2) a) (p : u.val.val < B.val.val) :
    ∃ t : Acc (R 2) b, fare B t u < fare B h z := by
  rcases d with e|⟨e,l⟩
  · refine ⟨h.inv e,?_⟩
    unfold fare
    apply lt_of_lt_of_le (add_lt_add_right ((R5TriProbe.compare _ _).mpr p) _)
    rw [← Ordinal.mul_succ]
    exact (mul_le_mul_right (Order.succ_le_of_lt (h.rank_lt_of_rel e)) _).trans
      (self_le_add_right _ _)
  obtain ⟨t,q⟩ := prepared h e
  exact ⟨t,(add_le_add_left (mul_le_mul_right q _) _).trans_lt
    (add_lt_add_right ((R5TriProbe.compare _ _).mpr l) _)⟩

theorem Route.bound (t : Route B) (r : t.runs x a z) (h : Acc (R 2) a) :
    ρ x ≤ ρ B + fare B h z := by
  induction x using (InvImage.wf ρ wellFounded_lt).induction generalizing a z with
  | h x ih =>
    apply le_of_not_gt
    intro l
    obtain ⟨k,p⟩ := R5PointAnchor.cofinal l
    have ok : B.val.val ≤ (child x k).val.val := by
      rw [←not_lt,←R5TriProbe.compare];exact not_lt.mpr ((self_le_add_right _ _).trans p)
    have nz : code x ≠ .nil := by
      intro e;rw [R5PointAnchor.rank_nil e] at l;exact l.not_ge bot_le
    obtain ⟨y,b,u,f,g,d,s⟩ := t.answer r nz k ok
    have low : ρ (child x k) ≤ ρ y := by rw [←not_lt,R5TriProbe.compare];exact not_lt.mpr f
    obtain ⟨v,m⟩ := s.less h (t.tie d)
    exact (p.trans low).not_gt ((ih y ((R5TriProbe.compare _ _).mpr g) d v).trans_lt
      (add_lt_add_right m _))

def Launch (B x : Cut) (a : Board) := ∃ (t : Route B) (z : Cut), t.runs x a z

theorem Launch.force (p : Launch B x a) (l : ρ B < ρ x) (e : ω ^ ρ x = ρ x)
    (h : Acc (R 2) a) : ρ x ≤ h.rank := by
  obtain ⟨t,z,r⟩ := p
  have q := t.bound r h
  have A := isPrincipal_add_omega0_opow (ρ x)
  have M := isPrincipal_mul_omega0_opow_opow (ρ x)
  rw [e] at A
  rw [e,e] at M
  have small := (R5TriProbe.compare z B).mpr (t.tie r)
  exact le_of_not_gt fun v => q.not_gt (A l (A (M l v) (small.trans l)))

theorem launch (h : Acc (R 2) a) (l : ρ x ≤ h.rank) (p : ρ z < ρ B) : Launch B x a := by
  let runs := fun (y : Cut) b u => u = z ∧ ∃ t : Acc (R 2) b, ρ y ≤ t.rank
  refine ⟨⟨runs,?_,?_⟩,z,rfl,h,l⟩
  · rintro y b u ⟨rfl,_⟩;exact (R5TriProbe.compare _ _).mp p
  rintro y b u ⟨uz,t,q⟩ nil k _
  subst u
  have d := R5PointAnchor.smaller nil k
  have o := d.trans_le q
  rw [Acc.rank_eq,Ordinal.lt_iSup_iff] at o
  obtain ⟨⟨c,w⟩,m⟩ := o
  exact ⟨child y k,c,z,le_rfl,(R5TriProbe.compare _ _).mp d,⟨rfl,t.inv w,Order.lt_succ_iff.mp m⟩,.inl w⟩
end
end R5ZBareSchedule
