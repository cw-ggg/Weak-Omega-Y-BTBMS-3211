import R5ZHistStartSpan
/-! 完整段中任一直接孩子的后缀，在投影上由一份旧后缀投影、补链得到。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}
variable {q w : ℕ} {l : Column} {J K : Forest}

theorem prefix_origin (base : A.length = x+1) (form : Formed V)
    (fr : ∀ c ∈ V.cols, PhysBT.below (x+1) c = true)
    (cl : Closes A (project x V) G) (eq : G.cols = B ++ a::U) (pay : paysFirst a x) :
    ∃ c R, V.cols = B.map (move x 1) ++ c::R ∧ paysFirst c (x+1) ∧
      Finish (A ++ B) (project x (forest (c::R))) (forest (a::U)) := by
  have ne : G ≠ Tree.empty := by rintro rfl;simp [Tree.empty,Tree.cols] at eq
  obtain ⟨P,l,r,J,q,H,c,R,rfl,k,u⟩ := last_origin form (.inr cl) ne
  obtain ⟨K,_,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := fin.split
  rcases locate eq with ⟨W,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,y⟩
  · refine ⟨move x 1 a,W.map (move x 1) ++ (move x 1 l ++ (q,H)::c)::R,?_,?_,?_⟩
    · simp [original,forest,Tree.cols]
    · simpa only [shiftVal,if_pos le_rfl] using (first_moved x 1).mpr pay
    have v := remove_pre (B := B) (P := a::W) (by simpa only [List.append_assoc] using u :
      Finish A (lastBit (B ++ a::W) l r J) (forest ((B ++ a::W) ++ (l ++ [(r,K)])::T)))
    rw [k.project (a::W) |>.symm] at v
    exact v
  · refine ⟨_,_,rfl,?_,?_⟩
    · have y := last_parent k pay (fr _ (List.mem_append.mpr (.inr List.mem_cons_self)))
      rwa [shiftVal,if_pos le_rfl] at y
    have v := remove_pre (B := B) (P := []) (by simpa only [List.append_nil] using u :
      Finish A (lastBit (B ++ []) l r J) (forest ((B ++ []) ++ (l ++ [(r,K)])::U)))
    rw [← k.project []] at v
    exact v
  rcases tail with rfl|rfl
  · simp at y
  have m : (closeLevel (A.length+P.length) (l ++ [(r,K)]))[W.length]? = some a := by
    rw [y,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  obtain ⟨_,f⟩ := chain_step m
  have e := Option.some.inj (pay.symm.trans (next_first f))
  omega

end R5Z.HistStart
