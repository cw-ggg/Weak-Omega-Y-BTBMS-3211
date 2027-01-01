import R5ZYFirstFive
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

open R5Z.YRestore (anchorY support)

/-- 两位块没有可失败的内部返回。 -/
theorem two_digits (h : 4 < i) : Native [4,i] := by
  obtain ⟨s,e,_⟩ := R5Z.Thin.head_of_high (l:=[4,i]) (by simp [h.le])
  refine native_iff.mpr ⟨⟨[i],rfl,by simpa using h⟩,s,e,?_⟩
  intro r d j l y
  have k := y.bound_end;rw [code_n,len,e] at k
  have := y.width;have := y.start;simp at k;omega

theorem five_single : Admissible [[4,5]] := by
  have b := native_iff.mp (two_digits (by decide : 4 < 5))
  apply admissible_iff.mpr
  refine ⟨fun _ h => (List.mem_singleton.mp h).symm ▸ b,List.pairwise_singleton _ _,?_⟩
  intro w k z a
  rw [List.mem_singleton.mp k] at a
  obtain ⟨t,g,_⟩ := (actual_iff (domain.mpr b)).mp a
  have m := g.small;have := (zone_strong g).1.wide;simp at m;omega

/-- 末尾 5 的两组停点测试都在原生许可域内。 -/
theorem third_five (h : 4 < i) : Native [4,i,5] := by
  obtain ⟨s,e,_⟩ := R5Z.Thin.head_of_high (l:=[4,i,5]) (by simp [h.le])
  have b : Double [4,i,5] := ⟨[i,5],rfl,by simpa using h⟩
  have k := input_raw e b
  have n : len s = 5 := by rw [len,e];rfl
  obtain ⟨g,p⟩ := under_digits (s:=s) (by decide : 2 < 3) (by omega) (by
    intro j y z;rw [show j=3 by omega,e];exact h)
  have f := k.five (by decide : 2 < 4) (by omega) (by rw [e];rfl)
  have no : ∀ ⦃a j⦄, 2 < j → ¬ (code s) a j 4 := by
    intro a j y m;exact y.not_ge ((f.high m).2 ((f.high m).1.antisymm (minG m)))
  refine native_iff.mpr ⟨b,s,e,?_⟩
  intro r d j l y
  have a := y.bound_end;rw [code_n,n] at a
  have := y.start;have := y.width
  obtain rfl : r = 2 := by omega
  obtain rfl : j = 3 := by omega
  obtain rfl : d = 1 := by omega
  obtain ⟨_,v,_,u⟩ := y.failed
  have z := v.carry (Nat.lt_succ_self _) p
  rw [push_right (by decide : 2 ≤ 2),push_right (by decide : 2 ≤ 3)] at z
  obtain ⟨_,_,t,r,_⟩ := u.1 (lt z) z (no (by decide : 2 < 2+1))
  omega

#guard stop [4,9,5] == 3
#guard anchorY [4,9,5] == [1,2,5,4]
#guard best [4,9,5] [1,2] < anchorY [4,9,5]
#guard support [4,9,5] == [1,2,5]
#guard K [4,9,5] == []
#guard stop [4,6,5] == 2
#guard anchorY [4,6,5] == [1,2,4]
#guard anchorY [4,8,9,12] == [1,2,4,5,8]
#guard SupportY.scan [4,8,9,12] == [(8,[12])]
#guard anchorY [4,8,9,12] < best [4,8,9,12] [1,2]
#guard support [4,8,9,12] == [1,2,5]
#guard K [4,8,9,12] == [[4,9]]

end R5ZYFirst
