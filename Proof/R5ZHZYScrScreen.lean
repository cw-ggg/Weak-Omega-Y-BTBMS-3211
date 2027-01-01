import R5ZHZYScrView

/-! 标准受检序与反向覆盖的剩余输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZHZYScr
open OneY.PairPTO.ACA Second R5WInternal R5ZHZYCover Encodable R4Validity
open scoped R5WCode
noncomputable section
variable {k m b : ℕ} {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}

def screen (m b : ℕ) : Screen := (Screen.uniform (program m b)).choose

theorem pass (R : RawModel W) (u : N) : (screen m b).pass W u ↔ Check m b R u :=
  (Screen.uniform (program m b)).choose_spec.2 R u

theorem keep (E : BTBMS.Forest) : (screen m b).keep (encode (enc E)) ↔ R5ZHZYPhys.P m b E := by
  rw [screen,(Screen.uniform (program m b)).choose_spec.1]
  exact exact_std

theorem sound (E : BTBMS.Forest) (_ : BTBMS.IsStd E) (p : R5ZHZYPhys.P m b E) :
    (screen m b).keep (encode (enc E)) := (keep E).mpr p

theorem earlier (x : Earlier k b) : (screen (k+1) b).keep (encode (enc x.val.val)) :=
  (screen (k+1) b).checked (R5ZHZYPhys.slots k b).2
    (fun h _ e p => R5ZHZYPhys.step h p e) sound x

theorem rank (k b : ℕ) : R5TriProbe.R (branch k b) ≤ (screen (k+1) b).order.otp :=
  (screen (k+1) b).rank earlier

def data (s : (screen (k+1) b).Supply (k+2)) : Data k b where
  screen := screen (k+1) b
  P := R5ZHZYPhys.P (k+1) b
  start := (R5ZHZYPhys.slots k b).2
  step h _ e p := R5ZHZYPhys.step h p e
  sound := sound
  supply := s

theorem reverse (s : ∀ b, (screen (k+1) b).Supply (k+2)) :
    R5TriProbe.R (R5ZFullPairRank.dst k true) ≤ OneY.PairPTO.seedRank (k+3) :=
  R5ZHZYCover.reverse fun b => ⟨data (s b)⟩
end
end R5ZHZYScr
