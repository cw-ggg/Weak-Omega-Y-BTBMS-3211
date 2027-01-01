import R5ZHistPrefixPure
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem deeperOrigin (base : A.length = x+1) (form : Formed V)
    (fr : ∀ c ∈ V.cols, PhysBT.below (x+1) c = true)
    (cl : Closes A (project x V) G) (eq : G.cols = B ++ a::U) (pay : paysFirst a p)
    (ge : x ≤ p) (lt : p+1 < x+1+B.length) :
    ∃ c R, V.cols = B.map (move x 1) ++ c::R ∧ paysFirst c (p+1) ∧
      Finish (A ++ B) (project x (forest (c::R))) (forest (a::U)) := by
  have ne : G ≠ Tree.empty := by rintro rfl;simp [Tree.empty,Tree.cols] at eq
  obtain ⟨P,l,r,J,q,H,c,R,rfl,k,u⟩ := last_origin form (.inr cl) ne
  obtain ⟨K,_,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := fin.split
  rcases locate eq with ⟨W,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,y⟩
  · refine ⟨move x 1 a,W.map (move x 1) ++ (move x 1 l ++ (q,H)::c)::R,?_,?_,?_⟩
    · simp [original,forest,Tree.cols]
    · simpa only [shiftVal,if_pos ge] using (first_moved x 1).mpr pay
    have v := remove_pre (B := B) (P := a::W) (by simpa only [List.append_assoc] using u :
      Finish A (lastBit (B ++ a::W) l r J) (forest ((B ++ a::W) ++ (l ++ [(r,K)])::T)))
    rw [← k.project (a::W)] at v;exact v
  · refine ⟨_,_,rfl,?_,?_⟩
    · have y := last_parent k pay (fr _ (List.mem_append.mpr (.inr List.mem_cons_self)))
      rwa [shiftVal,if_pos ge] at y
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
  simp only [List.length_append,List.length_singleton] at lt;omega

theorem intervalImage (h : Clear p z R) (le : p+1 ≤ z) : ∃ W, shift (p+1) (z-(p+1)) W = forest R := by
  let f (q : ℕ) := if q ≤ p then q else q-(z-(p+1))
  refine ⟨Tree.map f (forest R),?_⟩
  rw [shift,treeMap_map]
  apply map_fixed (z := z)
  intro B c H v q F m
  have a := h _ _ _ v _ _ m
  simp only [Function.comp_apply,f,shiftVal];split_ifs <;> omega

theorem intervalClear (e : shift (p+1) (z-(p+1)) D = forest R) (le : p+1 ≤ z) : Clear p z R := by
  have eq := Nat.add_sub_of_le le
  have y := clearOfImage e
  rwa [eq] at y
end R5Z.HistPrefix
