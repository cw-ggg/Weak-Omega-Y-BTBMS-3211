import R5ZHistoryPlace
/-! 每次回溯到供应价，仍是在当前输出森林中真实存在的位置。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p z : ℕ} {A B P R T U : Stack} {H V F J K G : Forest} {a b c : Column}

theorem revisit (m : (p,G) ∈ a) (k : Place (z+P.length+1) G U b K)
    (v : Place z F (P ++ a::R) c H) : Place z F (P ++ [a] ++ U) b K := by
  obtain ⟨t,j,y⟩ := v
  generalize e : P ++ a::R = X at y
  induction y generalizing P R with
  | @here z F i c g =>
    have d := split_get g
    rw [← e,List.append_assoc,List.cons_append] at d
    cases F with
    | node T =>
      change T = _ at d
      rw [d]; exact inside _ m k
  | @down z i j n F u r t T c H g f d ih =>
    let W := F.cols.take i
    let Y := F.cols.drop (i+1)
    have e' : W ++ u::T = P ++ a::R := by
      rw [e,List.take_add_one,g,Option.toList_some,List.append_assoc];rfl
    have h : F = forest (W ++ u::Y) := by
      cases F;exact congrArg forest (split_get g)
    have l : W.length = i := List.length_take.trans (min_eq_left (List.getElem?_eq_some_iff.mp g).1.le)
    rw [h]
    rcases locate e' with ⟨L,q,_⟩|⟨rfl,rfl,rfl⟩|⟨L,rfl,rfl⟩
    · rw [q,List.append_assoc,List.cons_append];exact inside _ m k
    · exact inside _ m k
    obtain ⟨v,D⟩ := r
    rw [show z+(W ++ [u] ++ L).length+1 = z+(i+1)+L.length+1 by simp [l];omega] at k
    have q := ih k (R := R) rfl
    rw [← Nat.add_assoc,← l] at q
    rw [List.append_assoc (W ++ [u]) L, List.append_assoc (W ++ [u])]
    exact inside Y (List.mem_of_getElem? f) q

theorem revisit_copy (P A : Stack) (a : Column)
    (s : ∃ p F, (p,F) ∈ a ∧ Place ((A ++ P).length+1) F U b K)
    (v : Place A.length V (P ++ [a] ++ B ++ T) c H) : Place A.length V (P ++ [a] ++ U) b K := by
  obtain ⟨p,F,m,k⟩ := s
  rw [List.length_append] at k
  simp only [List.append_assoc,List.singleton_append] at v
  exact revisit m k v

end R5Z.History
