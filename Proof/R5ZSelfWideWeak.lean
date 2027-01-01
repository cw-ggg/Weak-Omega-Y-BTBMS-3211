import R5ZSelfWidePeriods
/-! 由真实标尺支标定弱预算，并把每个严格余额送到更宽支的真后代。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZSelfWide
open R5ZSelfWindow (ruler read line readZero readValue partZero placed insertWord)
open R5ZSelfPeak (row calibration)
open R5Series.Figure.Gate (root_positive)
open R5TriProbe (R)
open OneY.Normalization (rank rank_interval)
open OneY.Numeric (ExpansionPath)
open Ordinal
noncomputable section
abbrev O := Ordinal.{0}
abbrev seed := R (line 0)

theorem row_inc : StrictMono (fun i => rank (row i)) := by
  intro i j h
  have a := R5ZSelfWindow.allParts.1 h
  dsimp only at a
  rw [calibration,calibration] at a
  exact (isNormal_mul_right (root_positive 0)).strictMono.lt_iff_lt.mp a

def step (m : ℕ) := (placed 0 m).choose_spec.choose

theorem step_raw (m : ℕ) : (step m).val.val = (R5ZSelfWindow.insert 0 m).2 :=
  (congrArg Prod.snd (placed 0 m).choose_spec.choose_spec.1).symm

def words (m : ℕ) := R5ZSelfWindow.start ++ (List.replicate m [4,5]).flatten

theorem step_read (m : ℕ) : ∃ s, s.val.val = words m ∧ R5ZSelfRank.Local (step m) s ∧
    OmegaY.PTO.rho s = OmegaY.PTO.b 2 * R (step m) ∧ ω ^ R (step m) = R (step m) := by
  have a := (placed 0 m).choose_spec.choose_spec
  have l := a.2.2.1.2.1
  refine ⟨_,?_,a.2.1,?_,l⟩
  · have t := insertWord 0 m;rw [a.1,readZero] at t;exact t
  rw [a.2.1.1.1.info.2,l];rfl

theorem step_inc : StrictMono (fun i => R (step i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨_,f,_,g,_⟩ := step_read i
  obtain ⟨_,u,_,v,_⟩ := step_read (i+1)
  apply (isNormal_mul_right (root_positive 0)).strictMono.lt_iff_lt.mp
  rw [←g,←v,R5Global.less,f,u,words,words,List.replicate_succ',List.flatten_append,←List.append_assoc]
  conv => lhs;rw [←List.append_nil (R5ZSelfWindow.start ++ _)]
  exact List.Lex.append_left _ .nil _

theorem seed_fixed : ω ^ seed = seed := (R5ZSelfWindow.doubleLine 0).1.2.1

theorem omega_small {a : O} (e : ω ^ a = a) : ω < a := by
  have h := (isNormal_opow one_lt_omega0).strictMono (R5ZFan.fixed_gt e)
  rw [opow_one,e] at h;exact h

theorem step_fixed (m : ℕ) : ω ^ R (step m) = R (step m) := (step_read m).choose_spec.2.2.2

theorem step_below (m : ℕ) : R (step m) < rank (row 1) := by
  obtain ⟨_,f,_,g,_⟩ := step_read m
  apply (isNormal_mul_right (root_positive 0)).strictMono.lt_iff_lt.mp
  rw [←g,←calibration,R5Global.less,f]
  change _ < (R5ZSelfWindow.part 0).val.val
  rw [partZero,words]
  cases m with
  | zero => decide
  | succ m =>
    rw [List.replicate_succ,List.flatten_cons]
    exact List.Lex.append_left _ (.rel (by decide : 4 < 24)) _

theorem step_zero : R (step 0) = seed := congrArg R (Subtype.ext (Subtype.ext (step_raw 0)))

theorem add_small {a b c : O} (e : ω ^ c = c) (l : a < c) (h : b < c) : a+b < c := by
  have t := isPrincipal_add_omega0_opow c;rw [e] at t;exact t l h

theorem mul_small {a b c : O} (e : ω ^ c = c) (l : a < c) (h : b < c) : a*b < c := by
  have t := isPrincipal_mul_omega0_opow_opow c;rw [e,e] at t;exact t l h

theorem pay {j m : ℕ} (hj : 1 ≤ j) {b : O} (hb : b < R (step m)) :
    ∃ t, ExpansionPath (row j) t ∧ rank t = R (step m) + b ∧ rank t < rank (row j) := by
  have l := step_inc (Nat.lt_succ_self m)
  have p := (add_small (step_fixed _) l (hb.trans l)).trans
    ((step_below _).trans_le (row_inc.monotone hj))
  obtain ⟨t,h,e⟩ := rank_interval _ _ p.le
  exact ⟨t,h,e,e.trans_lt p⟩
end
end R5ZSelfWide
