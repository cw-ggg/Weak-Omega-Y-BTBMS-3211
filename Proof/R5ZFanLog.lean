import R5ZFanSeparate

/-! 对应 `cnf(BT)` 的逐分量指数，保留与首分量的实际比较。 -/
set_option maxHeartbeats 1200000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global
open R5Series.Figure.Gate.Anchor (eq_rank)
open R5ZCheck.Outer (components)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {x y a v t : Cut}

def prepend (a : Forest) (xs : List Forest) :=
  match xs with
  | [] => [a]
  | b :: bs => if b ≤ a then a :: b :: bs else b :: bs

def logB (x : Forest) :=
  let (a,v) := separate x
  if a = rootBT then v else combine (prepend a (components v))

theorem sum (c : Ordinary.Clean a) (v : Cut) : ∃ t : Cut,
    combine (prepend a.val.val (components v.val.val)) = t.val.val ∧ R t = R a + R v := by
  rcases (zero_le : 0 ≤ R v).eq_or_lt with e|e
  · rw [empty.mpr e.symm,← e,add_zero]
    exact ⟨a,plus_empty _,rfl⟩
  obtain ⟨b,s,f⟩ := first e
  rw [f.head,prepend]
  split
  · next le =>
      have l : R b ≤ R a := le_of_not_gt fun d => le.not_gt ((R5TriProbe.compare _ _).mp d)
      have u := f.top.trans_le (mul_le_mul_left l ω)
      obtain ⟨y,k,r⟩ := add c u
      rw [← f.head,combine,List.foldr_cons,← combine,combine_components]
      exact ⟨_,k.symm,r⟩
  next n =>
    have l := (R5TriProbe.compare _ _).mpr (lt_of_not_ge n)
    rw [← f.head,combine_components]
    have g := ((Ordinary.clean_iff _).mp f.clean).2.add_eq_right l
    exact ⟨v,rfl,by rw [f.rank,← add_assoc,g]⟩

theorem log_rank (c : Ordinary.Clean x) :
    ∃ t : Cut, logB x.val.val = t.val.val ∧ R t = log ω (R x) := by
  obtain ⟨a,v,f⟩ := split c
  simp only [logB,f.scan,f.rank]
  split
  · next k => rw [unit.mp k,one_mul,log_opow one_lt_omega0];exact ⟨_,rfl,rfl⟩
  next n =>
    have g := ((strong a).mp f.base).resolve_left (fun e => n (unit.mpr e))
    rw [Power.power_eq g,log_opow one_lt_omega0]
    exact sum f.base.1 v

theorem log_spec (c : Ordinary.Clean x) :
    ∃ t : Cut, logB x.val.val = t.val.val ∧ ω ^ R t = R x := by
  obtain ⟨t,h,e⟩ := log_rank c
  obtain ⟨u,q⟩ := (Ordinary.clean_iff x).mp c
  exact ⟨_,h,by rw [e,Power.logarithm u q]⟩

theorem log_leaf (c : Ordinary.Clean x) : logB x.val.val = x.val.val ↔ leaf x.val.val := by
  obtain ⟨t,k,f⟩ := log_spec c
  rw [k,leaf_iff]
  constructor
  · intro e
    obtain rfl : t = x := Subtype.ext (Subtype.ext e)
    exact f
  intro e
  rw [eq_rank ((isNormal_opow one_lt_omega0).strictMono.injective (f.trans e.symm))]

theorem log_lt (c : Ordinary.Clean x) (d : logB x.val.val ≠ x.val.val) : logB x.val.val < x.val.val := by
  obtain ⟨t,k,e⟩ := log_rank c
  rw [k] at d ⊢
  apply (R5TriProbe.compare _ _).mp
  exact (e.trans_le (log_le_self _ _)).lt_of_ne (fun h => d (by rw [eq_rank h]))
end R5ZFan
