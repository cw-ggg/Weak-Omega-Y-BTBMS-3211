import R5ZFanLog

/-! `power(BT)` 的空表、删首块、吸收三支。 -/
set_option maxHeartbeats 1200000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global R5Global.Layers
open R5Series.Figure.Gate.Anchor (eq_rank)
open R5Series.Figure.Gate.Fall (powerB)
open R5ZCheck.Outer (components)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_fixed epsilonAbove_lt)
open scoped Ordinal
variable {x y a v b t : Cut}

def power (x : Forest) : Forest :=
  if x = .empty then rootBT else
    let xs := components x
    let b := xs.headD .empty
    let a := (separate b).1
    powerB a (if a ≠ rootBT ∧ b = a then combine xs.tail else x)

theorem First.upper (h : First b t x) (f : Split a v b) : R x < epsilonAbove (R a) := by
  have p : IsPrincipal (· + ·) (epsilonAbove (R a)) := by
    rw [← epsilonAbove_fixed (R a)];exact isPrincipal_add_omega0_opow _
  exact h.top.trans_le (Ordinary.principal_le f.top p)

theorem power_rank (x : Cut) : ∃ y : Cut, power x.val.val = y.val.val ∧ R y = ω ^ R x := by
  by_cases d : x.val.val = .empty
  · obtain ⟨a,_,e,_⟩ := R5Series.Figure.Nest.Floor.one_exists 0
    rw [power,if_pos d,empty.mp d,opow_zero]
    exact ⟨a,(unit.mpr e).symm,e⟩
  obtain ⟨b,t,h⟩ := first (nonempty.mp d)
  obtain ⟨a,v,f⟩ := split h.clean
  have u := h.upper f
  have k := (strong a).mp f.base
  rw [power,if_neg d,h.head]
  simp only [List.headD_cons,List.tail_cons,f.scan,combine_components]
  split
  · next g =>
      have z := k.resolve_left fun q => g.1 (unit.mpr q)
      obtain rfl : b = a := Subtype.ext (Subtype.ext g.2)
      obtain ⟨y,e,r,_⟩ := attach f.base (h.small.trans u)
      exact ⟨_,e,by rw [r,Power.power_eq z,h.rank]⟩
  next g =>
    obtain ⟨y,e,r,_⟩ := attach f.base u
    refine ⟨_,e,?_⟩
    by_cases m : a.val.val = rootBT
    · rw [r,unit.mp m,one_mul]
    have z := k.resolve_left fun q => m (unit.mpr q)
    have l := f.left.lt_of_ne fun q => g ⟨m,by rw [eq_rank q]⟩
    have p := ((Ordinary.clean_iff _).mp h.clean).2.add_eq_right l
    rw [r,Power.power_eq z,h.rank,← add_assoc,p]

theorem power_spec (x : Cut) : ∃ y : Cut,
    power x.val.val = y.val.val ∧ Ordinary.Clean y ∧ R y = ω ^ R x := by
  obtain ⟨y,e,r⟩ := power_rank x
  exact ⟨_,e,(Ordinary.clean_iff y).mpr (by rw [r];exact ⟨opow_pos _ omega0_pos,
    isPrincipal_add_omega0_opow _⟩),r⟩

theorem log_power (x : Cut) : logB (power x.val.val) = x.val.val := by
  obtain ⟨y,h,c,k⟩ := power_spec x
  obtain ⟨t,f,g⟩ := log_rank c
  rw [k,log_opow one_lt_omega0] at g
  rw [h,f,eq_rank g]

theorem power_log (c : Ordinary.Clean x) : power (logB x.val.val) = x.val.val := by
  obtain ⟨t,k,e⟩ := log_spec c
  obtain ⟨y,h,f⟩ := power_rank t
  rw [k,h,eq_rank (f.trans e)]

theorem power_lt (x y : Cut) : power x.val.val < power y.val.val ↔ x.val.val < y.val.val := by
  obtain ⟨b,f,k⟩ := power_rank x
  obtain ⟨a,g,l⟩ := power_rank y
  rw [f,g,← R5TriProbe.compare,← R5TriProbe.compare,k,l]
  exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt
end R5ZFan
