import R5ZFanDouble

/-! `finiteIndex(BT)` 的接受域精确到第一个 ε 极限。 -/
set_option maxHeartbeats 1200000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Layers
open BTBMS (Forest Tree)
open Ordinal
open OneY.PairPTO (epsilonAbove_le)
open scoped Ordinal
variable {x : Cut} {n : ℕ}

def finiteIndex (f : Forest) : Option ℕ :=
  if 2 ≤ f.cols.length ∧ f.cols.tail.all (· == doubleRoot) then some (f.cols.length-2) else none

theorem finite_read (n : ℕ) : finiteIndex (finite n) = some n := by
  simp [finiteIndex,finite,Tree.cols]

theorem index_iff (x : Cut) (n : ℕ) : finiteIndex x.val.val = some n ↔ x.val.val = finite n := by
  constructor
  · intro h
    rw [finiteIndex] at h
    split at h
    · next e =>
      have p : x.val.val ≠ .empty := by
        intro k;rw [k] at e;exact Nat.not_succ_le_zero _ e.1
      obtain ⟨cs,g⟩ := start (nonempty.mp p)
      rw [g,List.length_cons] at e h
      have w : ∀ c ∈ cs, c = doubleRoot := by simpa [List.all_eq_true] using e.2
      have k : cs.length = n+1 := by have := Option.some.inj h;omega
      have t : cs = List.replicate (n+1) doubleRoot := by
        rw [← k]
        clear h e g k
        induction cs with
        | nil => rfl
        | cons c cs ih => rw [List.length_cons,List.replicate_succ,← ih (fun a m => w a (.tail _ m)),w c (.head _)]
      rw [finite,← t,← g];cases x.val.val;rfl
    contradiction
  intro h;rw [h,finite_read]

theorem finite_iff (x : Cut) (n : ℕ) : finiteIndex x.val.val = some n ↔ R x = Eps.stage 1 (n+1) := by
  obtain ⟨a,e,_,k⟩ := finite_rank n
  rw [index_iff,e,← k]
  exact ⟨fun g => congrArg R (raw_injective g),fun g => by rw [R5Series.Figure.Gate.Anchor.eq_rank g]⟩

theorem finite_domain (x : Cut) : (∃ n, finiteIndex x.val.val = some n) ↔
    leaf x.val.val ∧ R x < Eps.ceilingE 1 := by
  constructor
  · rintro ⟨n,h⟩
    have r := (finite_iff _ _).mp h
    exact ⟨(leaf_iff _).mpr (by rw [r,Eps.stage_succ];exact OneY.PairPTO.epsilonAbove_fixed _),
      r.trans_lt (Eps.strict _ _)⟩
  rintro ⟨e,r⟩
  have k := (leaf_iff _).mp e
  obtain ⟨n,m⟩ := Ordinal.lt_iSup_iff.mp r
  suffices ∀ j, R x ≤ Eps.stage 1 j → ∃ i, R x = Eps.stage 1 (i+1) by
    obtain ⟨i,l⟩ := this n m.le
    exact ⟨i,(finite_iff _ _).mpr l⟩
  intro j
  induction j with
  | zero => exact fun l => ((fixed_gt k).not_ge l).elim
  | succ j ih =>
    intro t
    rcases le_or_gt (R x) (Eps.stage 1 j) with l|l
    · exact ih l
    exact ⟨j,t.antisymm (epsilonAbove_le l k)⟩
end R5ZFan
