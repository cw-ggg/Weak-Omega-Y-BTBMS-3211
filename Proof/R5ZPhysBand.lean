import R5ZPhysAppend

/-! 按原生 H 的实段。每笔实付唯一定位到本父首笔与其后的同父非增词。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {c : ColAddr} {i j k p q : ℕ} {V U : List Key} {R : Row Key}

theorem sorted_row (h : CondH E) (c : ColAddr) : Noninc (tokens (row E c)) := by
  have edge (j : ℕ) (l : j+1 < (raw E c).length) :
      EntryLe (raw E c)[j+1] (raw E c)[j] := by
    have z := List.getElem?_eq_getElem (show j < (raw E c).length by omega)
    have m := (get_entry.mp z)
    obtain ⟨a,g,_⟩ := Tree.colAt_of_entryAt m
    have mem := (Tree.mem_colAddrs_iff E _).mpr (Option.isSome_iff_exists.mpr ⟨_,g⟩)
    exact h c mem j _ _ z (List.getElem?_eq_getElem l)
  rw [Noninc,← List.isChain_iff_pairwise,List.isChain_iff_getElem]
  intro j l
  simp only [tokens,row,priceRow,List.length_map] at l
  simp only [tokens,row,priceRow,List.getElem_map]
  apply Prod.Lex.le_iff.mpr
  rcases edge j l with lt|⟨e,le⟩
  · exact .inl lt
  exact .inr ⟨e,le_of_not_gt (fun t => le.not_gt ((relKey_lt_iff _ _ _).mp t))⟩

theorem native_order (std : IsStd E) (c : ColAddr) : Noninc (tokens (row E c)) :=
  sorted_row (std_inL std).2.2.1 c

theorem parent_order (h : InL E) (a : (parents E c)[i]? = some p) (b : (parents E c)[j]? = some q)
    (l : i ≤ j) : q ≤ p := by
  have pair := sorted_row h.2.2.1 c
  rw [← parent_row,PhysBT.parent] at a b
  obtain ⟨u,x,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨v,y,rfl⟩ := Option.map_eq_some_iff.mp b
  obtain ⟨li,ex⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨lj,ey⟩ := List.getElem?_eq_some_iff.mp y
  have a := List.pairwise_map.mp pair
  have f : toLex v ≤ toLex u := by
    rw [← ex,← ey]
    exact a.rel_get_of_le (a := ⟨_,li⟩) (b := ⟨_,lj⟩) l
  exact (Prod.Lex.le_iff.mp f).elim le_of_lt (fun z => z.1.le)

theorem bill_at_range (h : InL E) (a : (parents E c)[j]? = some p)
    (b : (parents E c)[k]? = some p) (l : j ≤ k) :
    ∃ V, bill p V = ((row E c).drop j).take (k+1-j) ∧ V.length = k+1-j ∧ Noninc V := by
  let Z := ((row E c).drop j).take (k+1-j)
  have len : Z.length = k+1-j := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp b
    simp only [parents,List.length_map] at lt
    simp only [Z,List.length_take,List.length_drop,row,priceRow,raw,List.length_map]
    omega
  have all (x : ℕ × Key) (y : x ∈ Z) : x.1 = p := by
    obtain ⟨u,g⟩ := List.mem_iff_getElem?.mp y
    have v := (List.getElem?_eq_some_iff.mp g).1
    rw [len] at v
    unfold Z at g
    rw [List.getElem?_take_of_lt v,List.getElem?_drop] at g
    have r : (parents E c)[j+u]? = some x.1 := by rw [← parent_row,PhysBT.parent,g];rfl
    exact le_antisymm (parent_order h a r (by omega)) (parent_order h r b (by omega))
  refine ⟨keys Z,?_,(keys_length Z).trans len,?_⟩
  · rw [bill,keys,List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x y; exact Prod.ext (all x y).symm rfl
  · have d := List.pairwise_map.mp (sorted_row h.2.2.1 c)
    have t : Z.Pairwise (fun u v => toLex v ≤ toLex u) := d.drop.take
    apply List.pairwise_map.mpr
    apply t.imp_of_mem
    intro u v m n e
    exact ((Prod.Lex.le_iff.mp e).resolve_left ((all v n).trans (all u m).symm).not_lt).2

theorem first_slot (h : InL E) (pay : (parents E c)[k]? = some p) :
    ∃ j V, j ≤ k ∧ (parents E c)[j]? = some p ∧ bill p V = ((row E c).drop j).take (k+1-j) ∧
      V.length = k+1-j ∧ Noninc V ∧
      (j = 0 ∨ ∃ i q, j = i+1 ∧ (parents E c)[i]? = some q ∧ p < q) := by
  have ex : ∃ j, (parents E c)[j]? = some p := ⟨k,pay⟩
  let j := Nat.find ex
  have a : (parents E c)[j]? = some p := Nat.find_spec ex
  have l : j ≤ k := Nat.find_min' ex pay
  obtain ⟨V,u,v,t⟩ := bill_at_range h a pay l
  refine ⟨j,V,l,a,u,v,t,?_⟩
  rcases Nat.eq_zero_or_pos j with r|r
  · exact .inl r
  have b : j-1 < (parents E c).length := (Nat.sub_lt r (by decide)).trans (List.getElem?_eq_some_iff.mp a).1
  have w := List.getElem?_eq_getElem b
  refine .inr ⟨_,_,Nat.sub_add_cancel r |>.symm,w,(parent_order h w a (by omega)).lt_of_ne ?_⟩
  intro e
  exact Nat.find_min ex (show j-1 < j by omega) (e.symm ▸ w)

end R5Z.Phys
