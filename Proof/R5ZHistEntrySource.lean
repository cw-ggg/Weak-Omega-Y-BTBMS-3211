import R5ZHistEntryReturn
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem rowBare (x n z : ℕ) (h : s ∈ rowFees z (bar x n)) : ∃ i, i < n ∧ s = fee (i+1) := by
  obtain ⟨⟨a,i⟩,p,y⟩ := List.mem_flatMap.mp h
  have t : (priceRow z (bar x n))[i]? = some a := List.mem_zipIdx_iff_getElem?.mp p
  have l := (List.getElem?_eq_some_iff.mp t).1
  simp only [priceRow,List.length_map,bar,List.length_replicate] at l
  have u : (priceRow z (bar x n))[i]? = some (x,Tree.empty) := by
    rw [row_eq,bill,List.getElem?_map,fee,List.getElem?_replicate];simp [l]
  obtain rfl := Option.some.inj (t.symm.trans u)
  refine ⟨i,l,(List.mem_singleton.mp y).trans ?_⟩
  rw [due,cutQuery,row_eq,keys_bill,fee,List.take_replicate,min_eq_left l];exact nu_of_noninc (sorted_fee _)

theorem sourceMenu (k : ℕ) : s ∈ menu 0 (forest [[(0,forest [bar 1 1])],bar 0 (k+3)]) ↔
    s = [relKey 1 (forest [bar 1 1])] ∨ ∃ j, j ≤ k ∧ s = fee (j+3) := by
  have f : ((forest [[(0,forest [bar 1 1])],bar 0 (k+3)]).cols.head?.bind fun a => PhysBT.parent (priceRow 1 a) 0) = some 0 := rfl
  constructor
  · rw [menu,if_pos f]
    intro m
    obtain ⟨⟨B,c,F,v,y⟩,big,_⟩ := candidate_iff.mp m
    rcases v.cases' with ⟨T,e,_⟩|⟨P,a,T,p,H,U,e,h,t,rfl⟩
    · cases B with
      | nil => obtain rfl := (List.cons.inj e).1;exact .inl (List.mem_singleton.mp y)
      | cons b B =>
        obtain rfl := List.eq_nil_of_length_eq_zero (by have u := congrArg List.length e;simp at u;omega : B.length=0)
        obtain rfl := (List.cons.inj (List.cons.inj e).2).1
        obtain ⟨i,l,rfl⟩ := rowBare _ _ _ y
        have z := (strictMono_nat_of_lt_succ Bare.gt).lt_iff_lt.mp (show fee 2 < fee (i+1) from big)
        exact .inr ⟨i-2,by omega,by rw [show i-2+3=i+1 by omega]⟩
    have a0 : a ∈ [[(0,forest [bar 1 1])],bar 0 (k+3)] := by rw [e];simp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a0
    rcases a0 with rfl|rfl
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rcases t.cases' with ⟨T,e,_⟩|⟨V,a,W,p,H,X,e,h,u,_⟩
      · obtain rfl := List.eq_nil_of_length_eq_zero (by have z := congrArg List.length e;simp at z;omega : U.length=0)
        obtain rfl := (List.cons.inj e).1
        obtain ⟨i,l,rfl⟩ := rowBare _ _ _ y
        exact (big.not_ge ((strictMono_nat_of_lt_succ Bare.gt).monotone (by omega : i+1≤2))).elim
      have a0 : a ∈ [bar 1 1] := by rw [e];simp
      obtain rfl := List.mem_singleton.mp a0
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp h).2
      exact (empty_no_place u).elim
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp h).2
    exact (empty_no_place t).elim
  rintro (rfl|⟨j,l,rfl⟩)
  · rw [menu,if_pos f,candidate_iff]
    exact ⟨⟨[],_,_,here _ [] _ _,List.mem_cons_self⟩,leafBig 1,by
      intro v m;rw [List.mem_singleton.mp m];exact ⟨forest [bar 0 1],rfl⟩⟩
  rw [menu,if_pos f]
  have last : (priceRow 2 (bar 0 (k+3)))[j+2]? = some (0,Tree.empty) := by
    rw [row_eq,bill,List.getElem?_map,fee,List.getElem?_replicate];simp [show j+2<k+3 by omega]
  have full : due (priceRow 2 (bar 0 (k+3))) (j+2) = fee (j+3) := by
    rw [due,cutQuery,row_eq,keys_bill,fee,List.take_replicate,min_eq_left (by omega)];exact nu_of_noninc (sorted_fee _)
  rw [← full]
  exact actual_key (here _ [[(0,forest [bar 1 1])]] _ []) last (full.symm ▸ high_fee j) (full.symm ▸ early_fee _ _)
end R5Z.HistEntry
