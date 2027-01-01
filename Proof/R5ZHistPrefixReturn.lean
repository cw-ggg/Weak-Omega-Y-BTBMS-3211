import R5ZHistPrefixTerminal
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

/-- 较高门的右界在其实际匹配冠之下仍闭合。 -/
theorem shiftedPrefix (h : Host A b) (k : KeyOK A.length s) (P : Stack)
    (se : Sealed (A ++ [b]) D) :
    Sealed ((A ++ [b]) ++ (P ++ [crown A.length b s P])) (shift A.length (1+P.length) D) := by
  have u := received h.sound k.2.2 k.1 k.2.1 se
  have z := (gap_insert h.sound (by simp) P).append [headColumn A.length (A.length+1) b s]
  rw [List.length_append,List.length_singleton,List.map_singleton,crown_shift h.ear k.2.2] at z
  have t := z.seal.mpr u
  have r := gap_comp P.length (Nat.le_succ A.length) le_rfl D
  rw [show A.length.succ-A.length = 1 by omega,show A.length.succ+P.length-A.length=1+P.length by omega] at r
  rw [r, List.append_assoc (A ++ [b]) P] at t;exact t

theorem fixedBack (gap : Gap w 1 A B) (f : Formed D) (base : w ≤ g.x)
    (er : Early w g.s) (old : ∀ j : Port, j.x = g.x+1 → j.s = g.s →
      Protected j B (shift w 1 D) (shift w 1 D)) : Protected g A D D := by
  obtain ⟨j,t,r⟩ := raisePort g 1
  obtain ⟨K,y,_⟩ := protect_unique g A f
  have z := old j t r
  unfold Protected at z
  rw [betaShift base t r er] at z
  have e := shift_inj _ _ (close_same (gap_close gap y) z)
  subst K;exact y
end R5Z.HistPrefix
