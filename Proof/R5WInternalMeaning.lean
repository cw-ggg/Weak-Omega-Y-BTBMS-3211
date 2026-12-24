import R5WInternalStandard

/-! Eliminate the comparison program from the meaning of a comparison.
Only relations admitted by the arithmetic model are tested for closure. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WInternal
open R5WCode OneY.PairPTO.ACA Geo
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m)

def Lift (p : N → N → Prop) : N → N → Prop := First R (First R fun a b =>
  R.left a < R.left b ∨ R.left a = R.left b ∧ p (R.right a) (R.right b))

def Earlier (x y : N) := ∀ p : N → N → Prop, Bin R.M p →
  (∀ a ≤ x, ∀ b ≤ y, Lift R p a b → p a b) → p x y

theorem first_map {p q : N → N → Prop} {x y : N} (hx : ArrayOK R x) (hy : ArrayOK R y)
    (h : ∀ a < x, ∀ b < y, p a b → q a b) (e : First R p x y) : First R q x y := by
  obtain ⟨i,hi,s,d⟩ := e
  refine ⟨i,hi,s,d.imp_right fun u => ⟨u.1,?_⟩⟩
  exact h _ (hx.2.1 i u.1) _ (hy.2.1 i hi) u.2

theorem right_le (x : N) : R.right x ≤ x := by
  have h := R.right_le (R.left x) (R.right x)
  rw [R.less,R.pair_unpair] at h
  exact not_lt.mp h

theorem lift_map {u x y : N} {p q : N → N → Prop} (c : Core R D u) (hx : x ≤ u) (hy : y ≤ u)
    (h : ∀ a < x, ∀ b < y, p a b → q a b) : Lift R p x y → Lift R q x y := by
  refine first_map R (c x hx).1 (c y hy).1 ?_
  intro i li j lj
  refine first_map R (c i (li.le.trans hx)).1 (c j (lj.le.trans hy)).1 ?_
  intro a ha b hb d
  exact d.imp_right fun e => ⟨e.1,h _ ((right_le R a).trans_lt (ha.trans li)) _
    ((right_le R b).trans_lt (hb.trans lj)) e.2⟩

/-- The two arrays may have nonstandard lengths and nonstandard nesting depth. -/
theorem meaning {u x y : N} (c : Core R D u) (hx : x ≤ u) (hy : y ≤ u) :
    W (indexOf D.compare.program) x y ↔ Earlier R x y := by
  let r := W (indexOf D.compare.program)
  have eq (a b : N) (ha : a ≤ u) (hb : b ≤ u) : r a b ↔ Lift R r a b := (c a ha).2 b hb
  constructor
  · intro lt p hp step
    by_contra fail
    let bad := fun a b => a ≤ x ∧ b ≤ y ∧ r a b ∧ ¬p a b
    have small : Bin R.M bad := fun ha hb => (ha.le (R.M.K x)).and ((hb.le (R.M.K y)).and
      ((R.relation _ ha hb).and (hp ha hb).neg))
    obtain ⟨a,⟨b,ha,hb,l,no⟩,least⟩ := R.M.least (R.M.ex small) ⟨x,y,le_rfl,le_rfl,lt,fail⟩
    have ax := ha.trans hx
    have by' := hb.trans hy
    refine no (step a ha b hb (lift_map R D c ax by' ?_ ((eq a b ax by').mp l)))
    intro i ia j jb edge
    by_contra miss
    exact not_lt.mpr (least i ⟨j,ia.le.trans ha,jb.le.trans hb,edge,miss⟩) ia
  · intro h
    exact h r (R.relation _) fun a ha b hb => (eq a b (ha.trans hx) (hb.trans hy)).mpr

theorem core_pair {x y : N} (cx : Core R D x) (cy : Core R D y) :
    W (indexOf D.compare.program) x y ↔ Earlier R x y := by
  rcases le_total x y with h|h
  · exact meaning R D cy h le_rfl
  · exact meaning R D cx le_rfl h

end
end R5WInternal
