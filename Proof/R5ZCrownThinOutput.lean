import R5ZCrownThinScan

/-! `primitive` 的四种出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale Machine R5Series
open OmegaY.Expansion Dynamics
open Letter
variable {w s r : Expr} {n : ℕ}

def finish (w : Word) (R : Sheet) (n : ℕ) (u : Word) : Word :=
  if n = w.length then
    if above R (n-1) then u else u ++ w.tail
  else if digit w n ≤ 4 then u ++ w.tail
  else
    let p := parent R n
    let v := u ++ [digit u (p-1) + 1]
    if w.length = n+1 ∧ digit w n = digit w p + 1 then v else v ++ w.tail

def primitive (w : Word) :=
  if w.length = 2 then w else
    let R := input w
    let n := scan w R 2 (w.length-2)
    finish w R n (unpack R n)

theorem finish_eq (b : R5Z.Thin.Block w) (f : Letter.Output w n s r) :
    finish w.val (input w.val) n s.val = r.val := by
  unfold finish
  rcases f with ⟨e,h⟩|⟨l,d,y⟩|⟨l,d,p,g,k,y⟩
  · have := R5Z.Thin.thin_length b.toThin
    rw [if_pos e]
    have v := above_iff (show n-1 < len w by omega)
    rcases h with ⟨a,rfl⟩|⟨a,y⟩
    · rw [if_pos (v.mpr a)]
    rw [if_neg (mt v.mp a),y]
  · rw [if_neg l.ne,digit_eq l,if_pos d,y]
  rw [if_neg l.ne,digit_eq l,if_neg d.not_ge,parent_eq l g.1]
  dsimp only [Nat.succ_sub_one]
  rw [digit_eq k,digit_eq (g.1.path.lt.trans l),y]
  unfold len
  split <;> simp

theorem primitive_eq (b : R5Z.Thin.Block w) (g : Loop w r) : primitive w.val = r.val := by
  unfold Loop at g
  unfold primitive
  split at g
  · next h => rw [if_pos h,g]
  next h =>
    obtain ⟨j,u,f,a,m⟩ := g
    rw [if_neg h]
    dsimp only
    rw [scan_eq b f,unpack_eq a f.1 (halt_le f),finish_eq b m]

end R5Z.CrownThin
