import R5SeriesFigureDecode
import R5SeriesFigureProjection

/-! 只在普通侧实际展开的双向程序。弱词方向按第二父号的链长核对前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure.Direct
open BTBMS (Forest)
open Digit (digits decode decode_eq)
open Project (accept cutB topB lowerB)

def scanY (s : List ℕ) (K N : ℕ) : ℕ → ℕ → Forest → Option Forest :=
  Nat.rec (motive:=fun _ => ℕ → Forest → Option Forest)
    (fun i x => if i = N then some x else none)
    (fun _ again i x =>
      if i = N then some x else
      if digits K x (i+1-3) = s.take (i+1+2) then again (i+1) x else
      if 0 < topB x i then again i (lowerB N i x) else none)

def runY (s : List ℕ) (K N : ℕ) : Option Forest :=
  if 3 ≤ N then scanY s K N (budget N) 3 (Ladder.ordinary 8 K (some (N-3))) else none

def toOrdinary (s : List ℕ) : Option Forest := do
  let x ← runY s (tierY s) (s.length-2)
  if decode x = s then some x else none

def toWeak (x : Forest) := if accept x then some (decode x) else none

variable {K N j i : ℕ} {p : Data}

theorem scan_eq (s : List ℕ) (n : ℕ) (u : Script K N i p) :
    scanY s K N n i p.2 = (scan (checkY s) N n i p).map Prod.snd := by
  induction n generalizing i p with
  | zero =>
    rw [scan_zero]
    change (if i = N then some p.2 else none) = _
    split <;> rfl
  | succ n ih =>
    rw [scan_succ]
    change (if i = N then some p.2 else
      if digits K p.2 (i+1-3) = s.take (i+1+2) then scanY s K N n (i+1) p.2 else
      if 0 < top p i then scanY s K N n i (lower N i p).2 else none) = _
    rcases u.valid.2.2.2.eq_or_lt with rfl|l
    · rw [if_pos rfl,if_pos rfl];rfl
    have h := u.valid.2.2.1
    have e : digits K p.2 (i+1-3) = (cut p (i+1)).1 := by
      rw [Digit.digits_eq u.valid.1 (by rw [u.valid.2.1];omega),Nat.add_sub_of_le (by omega : 3 ≤ i+1)]
      rfl
    simp only [if_neg l.ne,e,checkY,decide_eq_true_eq]
    split
    · exact ih (u.advance l)
    split
    · next a => exact ih (u.change l a)
    rfl

theorem run_eq (s : List ℕ) (K N : ℕ) :
    runY s K N = (run K N (checkY s)).map Prod.snd := by
  rw [runY,run]
  split
  · next h => exact scan_eq s _ (.start h)
  rfl

theorem forward (s : List ℕ) : toOrdinary s = Figure.toOrdinary s := by
  rw [toOrdinary,Figure.toOrdinary,run_eq]
  cases e : run (tierY s) (s.length-2) (checkY s) with
  | none => rfl
  | some p => simp [decode_eq (sound e)]

theorem back (x : Forest) : toWeak x = Figure.toWeak x := by
  rw [toWeak]
  split
  · next h =>
    obtain ⟨K,s,r⟩ := (Project.accept_iff x).mp h
    rw [(Figure.pair r).2.1,decode_eq r]
  next h =>
    exact Eq.symm (Option.eq_none_iff_forall_not_mem.mpr
      (fun s e => h ((Project.accept_iff _).mpr (by
        obtain ⟨K,r⟩ := (Figure.graph s x).mp ((Figure.inverse s x).mpr e)
        exact ⟨K,_,r⟩))))

theorem graph (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ ∃ K, Reach K (s,x) := by
  rw [forward, Figure.graph]

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [forward,back,Figure.inverse]

end R5Series.Figure.Direct

namespace R5Translator
open R5Series.Figure (Direct.forward Direct.back)

def figuresDirect : Translation where
  toOrdinary := R5Series.Figure.Direct.toOrdinary
  toWeak := R5Series.Figure.Direct.toWeak
  sound := by
    intro s x e;rw [R5Series.Figure.Direct.forward] at e;exact figures.sound e
  inverse := R5Series.Figure.Direct.inverse

theorem figuresDirect_eq : figuresDirect = figures := by
  unfold figuresDirect figures
  congr 1
  · exact funext R5Series.Figure.Direct.forward
  exact funext R5Series.Figure.Direct.back

end R5Translator
