import R5ZHistoryOrigin
/-! 同层任意位置相对真正末列的三分。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z i : ℕ} {A B P R T U : Stack} {H V F J K G : Forest} {a b c l : Column}

theorem chain_tail (h : closeLevel z a = B ++ c::R) : R = closeLevel (z+B.length+1) c := by
  induction B generalizing z a with
  | nil =>
    rw [close_eq] at h
    cases t : nextMin z a with
    | none => rw [t] at h;contradiction
    | some d =>
      rw [t] at h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h; rfl
  | cons d B ih =>
    rw [close_eq] at h
    cases t : nextMin z a with
    | none => rw [t] at h;contradiction
    | some v =>
      rw [t] at h
      obtain ⟨rfl,k⟩ := List.cons.inj h
      rw [List.length_cons,show z+(B.length+1) = z+1+B.length by omega];exact ih k

theorem index_horizontal (le : w < A.length)
    (k : Last w l p J q H c T)
    (e : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::R)))
    (h : R = [] ∨ R = closeLevel (A.length+P.length) (l ++ [(p,K)]))
    (y : P ++ (l ++ [(p,K)])::R = B ++ a::U) :
    Origin w A (original w P l q H c T) B a (PhysBT.body (A.length+B.length) U) := by
  rcases locate y with ⟨W,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,b⟩
  · let Z := (move w 1 l ++ (q,H)::c)::T
    let Q := B ++ [a]
    rw [original,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
    have z := original_body (z := A.length+B.length) (by omega) k (P := W) (A := A ++ Q) (K := K) (T := R)
    rw [show B ++ a::W = Q ++ W by simp [Q]] at e
    have proof := z (remove_pre e)
    refine .retained (aligned_map w B) (tied_map _ _ _ _ _) (here _ _ _ _) ?_
    rw [List.length_map,show A.length+1+B.length = A.length+B.length+1 by omega,List.append_assoc]
    exact proof
  · apply Origin.terminal
    rw [List.length_append]
    rcases h with rfl|rfl
    · exact empty_le_D3 _
    exact body_le_all _ _
  apply Origin.terminal
  rcases h with rfl|rfl
  · simp at b
  have eq := chain_tail b
  rw [show (A ++ (P ++ [l ++ [(p,K)]] ++ W)).length = A.length + P.length + W.length + 1 by
      simp;omega,← eq]
  exact body_le_all _ _

end R5Z.History
