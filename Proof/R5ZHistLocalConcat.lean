import R5ZHistLocalNative
/-! 同胞序的拼接。前后首父同号时，悬空区间迫使共同首父就是本根。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem first_mapped {d w : ℕ} (h : paysFirst (move w d a) x) :
    ∃ y, paysFirst a y ∧ x = shiftVal w d y := by
  cases a with
  | nil => contradiction
  | cons u a => exact ⟨_,rfl,(Option.some.inj h).symm⟩

theorem ranked_move (l : w ≤ z) (h : Ranked z T) (d : ℕ) : Ranked (z+d) (T.map (move w d)) := by
  intro P a U e x m B c V g y
  obtain ⟨P',a',U',e',rfl,rfl,rfl⟩ := split_map e
  obtain ⟨B',c',V',g',rfl,rfl,rfl⟩ := split_map g
  obtain ⟨u,h1,rfl⟩ := first_mapped m
  have h2 := (first_moved w d).mp y
  rw [List.length_map,List.length_map,show z+d+P'.length+1+B'.length=z+P'.length+1+B'.length+d by omega,
    show z+d+P'.length=z+P'.length+d by omega]
  exact (price_shift_le (by omega) (by omega) _ _ _).mpr (h _ _ _ e' u h1 _ _ _ g' h2)

theorem ranks_concat (h : Ranked z P) (g : Ranked (z+P.length) T)
    (cross : ∀ U a R, P = U ++ a::R → ∀ y, paysFirst a y → ∀ B c V, T = B ++ c::V → paysFirst c y →
      tokens (priceRow (z+P.length+B.length) c) ≤ tokens (priceRow (z+U.length) a)) : Ranked z (P ++ T) := by
  induction P generalizing z with
  | nil => exact g
  | cons a P ih =>
    rw [List.cons_append,ranked_cons]
    obtain ⟨u,d⟩ := ranked_cons.mp h
    rw [show z+(a::P).length=z+1+P.length by simp;omega] at g cross
    refine ⟨?_,ih d g ?_⟩
    · intro y m B c V e k
      rcases List.append_eq_append_iff.mp e with ⟨R,rfl,r⟩|⟨R,rfl,r⟩
      · rw [List.length_append,← Nat.add_assoc];exact cross [] a P rfl y m _ _ _ r k
      cases R with
      | nil => simpa using cross [] a _ rfl y m [] _ _ r.symm k
      | cons a R =>
        obtain ⟨rfl,_⟩ := List.cons.inj r.symm
        exact u _ m _ _ R rfl k
    intro U c R e y m B v V f b
    have r := cross (a::U) c R (by rw [e];rfl) y m _ _ _ f b
    rw [show z+(a::U).length=z+1+U.length by simp;omega] at r
    exact r

theorem first_crown (er : Early x s) (hi : two < s) (b : Column) (P : Stack) :
    paysFirst (crown x b s P) x := by
  rw [← first_parent (x+1+P.length),History.crown,head_relative (by omega) _ er,reply]
  exact bill_at _ _ _ (by cases s with
    | nil => exact (List.not_lt_nil _ hi).elim
    | cons => simp)

theorem crown_price (er : Early x s) (b : Column) (P : Stack) :
    priceRow (x+1+P.length) (crown x b s P) = priceRow (x+1) (headColumn x (x+1) b s) := by
  rw [History.crown,head_relative (by omega) _ er,head_relative (by omega) _ er]

theorem first_fixed (d : ℕ) : paysFirst (move (x+1) d a) x ↔ paysFirst a x := by
  simpa [shiftVal,Nat.not_succ_le_self] using first_moved (x+1) d (x := x) (c := a)

end R5Z.HistLocal
