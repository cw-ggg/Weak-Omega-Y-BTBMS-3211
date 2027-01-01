import R5ZYFirst
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYFirst
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

open R5Z.CrownThin (input)
open R5Z.YRestore (bad seek anchorY)

def stop (w : Word) := seek (1 :: 2 :: w) (input (1 :: 2 :: w)) 2 ((1 :: 2 :: w).length-3)

theorem before_five (l : i < w.idxOf 5) (b : i < w.length) : w[i] ≠ 5 := by
  induction w generalizing i with
  | nil => contradiction
  | cons a w ih =>
    by_cases y : a = 5
    · subst a;rw [List.idxOf_cons_self] at l;omega
    rw [List.idxOf_cons_ne _ y] at l
    cases i with
    | zero => exact y
    | succ i => exact ih (Nat.lt_of_succ_lt_succ l) (Nat.lt_of_succ_lt_succ b)

/-- 真实首个 5 的位置来自原始块。更早若有坏格，直接锚早已停下。 -/
theorem first_five (p : Native w) (m : 5 ∈ w) :
    stop w ≤ w.idxOf 5 + 1 ∧
    (stop w = w.idxOf 5 + 1 ↔ ∀ i, 0 < i → i < w.idxOf 5 → bad (input (1 :: 2 :: w)) (i+2) = 0) ∧
    (stop w = w.idxOf 5 + 1 → anchorY w =
      LetterRun.decode (YRestore.project (input (1 :: 2 :: w)) (stop w)) ++ [4]) := by
  obtain ⟨_,⟨v,a,_⟩⟩ := run_exists (native_permitted.mp p)
  obtain ⟨t,s,n,e,k,r⟩ := a
  have c := k.cut
  have width := r.width
  have w₀ : len t = w.length+2 := by rw [len,e];simp
  have st : stop w = n := by
    rw [stop,←e];exact YRestore.seek_eq k r le_rfl c (by unfold len at *;omega)
  have pos : 0 < w.idxOf 5 := by
    obtain ⟨_,f,_⟩ := p.1;rw [f,List.idxOf_cons_ne _ (by decide : 4 ≠ 5)];omega
  have index := List.idxOf_lt_length_iff.mpr m
  have digit (i) (b : i < w.length) : num t.val (i+2) = w[i] := by
    rw [e,num,List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_eq_getElem b];rfl
  have at₅ := (digit _ index).trans (List.getElem_idxOf index)
  have le : n ≤ w.idxOf 5 + 1 := by
    by_contra! y
    exact (k.pass (by omega : 1 < w.idxOf 5+1) y).1 at₅
  rw [st];refine ⟨le,⟨?_,?_⟩,?_⟩
  · intro z i h l;rw [←e]
    exact (YRestore.bad_zero (by omega : 2 < i+2) (by omega)).mpr
      (k.pass (by omega : 1 < i+1) (by omega)).2
  · intro h;apply le.antisymm;by_contra! l
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have d : num t.val (i+2) ≠ 5 := by rw [digit i (by omega)];exact before_five (by omega) _
    have y := h i (by omega) (by omega);rw [←e] at y
    rcases r with ⟨b,_⟩|⟨_,a,_⟩|⟨b,_,_,_,_,a,_⟩
    · omega
    · exact d a
    exact (YRestore.bad_zero (by omega : 2 < i+2) b).mp y _ a.1
  intro h
  unfold anchorY;dsimp only
  rw [show seek (1 :: 2 :: w) (input (1 :: 2 :: w)) 2 ((1 :: 2 :: w).length-3) = n from st,
    ←e,YRestore.close,if_neg (show t.val.length ≠ n+1 by change len t ≠ _;omega),if_pos (by rw [h];exact at₅)]

end R5ZYFirst
