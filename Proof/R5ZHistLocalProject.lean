import R5ZHistLocalEach
/-! 任一公用首段给定的上限同时穿过投影截口、内价递归和最低补全。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem project_limit (le : w ≤ x) (lt : x < A.length) (v : Formed V) (fund : Funded A Q)
    (h : Limit (x+1) (A.length+1) V (fees w 1 Q))
    (g : x = w → Limit w (A.length+1) V (fees w 1 Q))
    (f : Finish A (project w V) G) : Limit x A.length G Q := by
  induction v generalizing A G with
  | @node X ne ok ih =>
    by_cases empty : G = Tree.empty
    · rw [empty];exact limit_empty _ _ _
    obtain ⟨P,l,p,J,q,H,c,R,e,k,u⟩ := last_origin (.node ne ok) f empty
    rw [e] at h g
    obtain ⟨K,_,fin,hor⟩ := finish_split u
    obtain ⟨T,rfl,tail⟩ := hor.split
    let a := move w 1 l ++ (q,H)::c
    have r : a ∈ X := by rw [Tree.node.inj e];simp [a]
    have m : (q,H) ∈ a := by simp [a]
    have g' (y : ℕ) (l : Limit y (A.length+1) (original w P l q H c R) (fees w 1 Q)) :
        Charge y ((A ++ P).length+1) a (fees w 1 Q) := by
      have o := (limit_cons.mp (limit_append.mp l).2).1
      rw [List.length_map,show A.length+1+P.length=(A ++ P).length+1 by simp;omega] at o
      exact o
    have base : x < (A ++ P).length := by simp;omega
    have a0 := fund.extend (List.prefix_append _ P)
    have good : Limit x ((A ++ P).length+1) K Q := by
      by_cases off : K = Tree.empty
      · rw [off];exact limit_empty _ _ _
      have t0 : J ≠ Tree.empty := by
        rintro rfl;rcases fin with y|y
        · exact off y
        exact off (Protect.close_same y .empty)
      have y := (last_nonempty k t0).2.1
      rw [← y] at fin
      have len : (A ++ P ++ [l ++ [(p,K)]]).length = (A ++ P).length+1 := by rw [List.length_append,List.length_singleton]
      rw [← len]
      exact ih _ r _ m (by rw [len];omega) (a0.extend (List.prefix_append _ _))
        (by rw [len];exact (g' _ h).2 _ m) (fun eq => by rw [len];exact (g' _ (g eq)).2 _ m) fin
    have line := project_charge le base k fin a0 (g' _ h) (fun eq => g' _ (g eq)) good
    rw [limit_append]
    refine ⟨(limit_move (w := w) (d := 1) (by omega)).mp ?_,?_⟩
    · rw [Phys.shift_cols,shiftVal,if_pos le];exact (limit_append.mp h).1
    rw [List.length_append] at line
    rcases tail with rfl|rfl
    · exact limit_cons.mpr ⟨line,limit_empty _ _ _⟩
    exact min_limit (by omega) line fund.low (fun _ b => fund.stable _ (by omega) _)

end R5Z.HistLocal
