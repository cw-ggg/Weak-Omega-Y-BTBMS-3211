import R5ZHistGrowthBoundary
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 对正向单列原件的清单，连虚额分支一并核对。 -/
theorem source_keys (m : ℕ) : s ∈ menu 0 (forest [bar 0 (m+3)]) ↔ ∃ i, i ≤ m ∧ s = fee (i+3) := by
  have a : ((forest [bar 0 (m+3)]).cols.head?.bind fun a => PhysBT.parent (priceRow 1 a) 0) = some 0 := rfl
  rw [menu,if_pos a]
  have atslot (i : ℕ) (h : i < m+3) : (priceRow 1 (bar 0 (m+3)))[i]? = some (0,Tree.empty) := by
    rw [row_eq,bill,List.getElem?_map,fee,List.getElem?_replicate];simp [h]
  have val (i : ℕ) (h : i < m+3) : due (priceRow 1 (bar 0 (m+3))) i = fee (i+1) := by
    rw [due,cutQuery,row_eq,keys_bill,fee,List.take_replicate,min_eq_left h];exact nu_of_noninc (sorted_fee _)
  constructor
  · intro mem
    obtain ⟨⟨B,c,F,v,u⟩,big,_⟩ := candidate_iff.mp mem
    have z : Ladder 0 m [bar 0 (m+3)] := .step .nil
    obtain ⟨T,e,_⟩ := z.location v
    cases B with
    | cons => simp at e
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      obtain ⟨⟨a,i⟩,p,y⟩ := List.mem_flatMap.mp u
      have t : (priceRow 1 (bar 0 (m+3)))[i]? = some a := List.mem_zipIdx_iff_getElem?.mp p
      have l := (List.getElem?_eq_some_iff.mp t).1
      simp only [priceRow,List.length_map,bar,List.length_replicate] at l
      obtain rfl := Option.some.inj (t.symm.trans (atslot i l))
      have eq : s = fee (i+1) := (List.mem_singleton.mp y).trans (val i l)
      rw [eq] at big
      have j := (strictMono_nat_of_lt_succ gt).lt_iff_lt.mp (show fee 2 < fee (i+1) from big)
      exact ⟨i-2,by omega,by rw [eq,show i-2+3=i+1 by omega]⟩
  rintro ⟨i,h,rfl⟩
  have k : i+2 < m+3 := by omega
  rw [← val _ k]
  exact actual_key (B := []) (here 1 [] _ []) (atslot _ k)
    ((val _ k).symm ▸ high_fee i) ((val _ k).symm ▸ early_fee _ _)

end R5Z.HistGrowth
