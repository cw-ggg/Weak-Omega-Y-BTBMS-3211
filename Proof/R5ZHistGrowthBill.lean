import R5ZHistGrowthFront
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

private theorem hit_late (h : Hit w H J) (y : ∃ a, relKey (w+1+1) H = relKey w a) : False := by
  obtain ⟨a,u⟩ := y
  have r := relKey_shift w 1 1 w le_rfl a
  have t := relKey_shift w 1 1 (w+1) (Nat.le_succ w) (shift w 1 a)
  rw [one_mul,kappa_fix _ _ _ _ le_rfl] at r
  rw [one_mul,r,kappa_fix _ _ _ _ le_rfl] at t
  have e := relKey_injective (w+1+1) (u.trans t.symm)
  rw [e] at h
  exact disjoint h

private theorem length_bill (h : Early w s) (last : Last w l p J q H c R)
    (front : bill (w+1) s <+: priceRow (w+1+1) (move w 1 l ++ (q,H)::c))
    (big : tokens (bill (w+1) s) < tokens (priceRow (w+1+1) (move w 1 l ++ (q,H)::c))) :
    s.length ≤ l.length := by
  by_contra! short
  obtain ⟨T,t⟩ := front
  have y : T ≠ [] := by rintro rfl;rw [List.append_nil] at t;rw [t] at big;exact lt_irrefl _ big
  have k := t
  have atslot := congrArg (fun L => L[l.length]?) t
  have len : (move w 1 l).length = l.length := by simp [move,mapCol_eq_map]
  rw [List.getElem?_append_left (by simp [bill,short] : l.length < (bill (w+1) s).length),
    bill,List.getElem?_map,List.getElem?_eq_getElem short,priceRow,List.getElem?_map,
    List.getElem?_append_right (by omega),len,Nat.sub_self,List.getElem?_cons_zero] at atslot
  have u : (w+1,s[l.length]) = (q,relKey (w+1+1) H) := Option.some.inj atslot
  cases last with
  | whole _ _ f _ =>
    subst c
    have a := congrArg List.length k
    simp only [List.length_append,bill,List.length_map,priceRow,len,List.length_cons,List.length_nil] at a
    have b := List.length_pos_iff.mpr y
    omega
  | found _ e =>
    rcases e with ⟨rfl,_,_⟩|⟨_,hh⟩
    · exact (Nat.succ_ne_self _ (Prod.mk.inj u).1).elim
    apply hit_late hh
    rw [← (Prod.mk.inj u).2]
    exact h _ (List.getElem_mem short)

theorem front_transfer (er : Early w s) (last : Last w l p J q H c R)
    (front : bill (w+1) s <+: priceRow (w+1+1) (move w 1 l ++ (q,H)::c))
    (big : tokens (bill (w+1) s) < tokens (priceRow (w+1+1) (move w 1 l ++ (q,H)::c))) :
    bill w s <+: priceRow (w+1) (l ++ [(p,K)]) := by
  have y := length_bill er last front big
  have r : bill (w+1) s <+: priceRow (w+1+1) (move w 1 l) := by
    apply List.prefix_iff_eq_take.mpr
    have u := List.prefix_iff_eq_take.mp front
    rw [priceRow,List.map_append,List.take_append_of_le_length (by simpa [bill,move,mapCol_eq_map] using y)] at u
    exact u
  rw [priceRow,List.map_append];exact (lower_bill er r).trans (List.prefix_append _ _)

end R5Z.HistGrowth
