import R5ZHistPendingInstance
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem richMenu : menu 0 (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) = [fee 3,fee 4,[relKey 1 (forest [bar 1 1])]] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (by decide)
  intro u
  unfold menu candidates
  have h : gather (sizeOf (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4])) 1 (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) = [[relKey 1 (forest [bar 1 1])],fee 1,fee 1,fee 2,fee 3,[relKey 1 (forest [bar 1 1])],fee 1,fee 1,fee 2,fee 3,fee 4] := by rfl
  rw [if_pos (by rfl),List.mem_mergeSort,List.mem_dedup,h]
  have f : List.filter (fun t : List Key => decide (two < t) && t.all (early 0))
      [[relKey 1 (forest [bar 1 1])],fee 1,fee 1,fee 2,fee 3,[relKey 1 (forest [bar 1 1])],fee 1,fee 1,fee 2,fee 3,fee 4] =
      [[relKey 1 (forest [bar 1 1])],fee 3,[relKey 1 (forest [bar 1 1])],fee 3,fee 4] := by rfl
  rw [f];simp only [List.mem_cons,List.not_mem_nil];tauto

theorem richDraw : Draw 0 [] (fee 3) (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) [[(0,forest [bar 1 1])]] [[(2,forest [bar 3 1])],bar 2 4] (forest [[(1,forest [bar 2 1])],bar 1 4]) := by
  refine ⟨⟨port3.1,by intro _ e;contradiction⟩,by rfl,?_,by rfl⟩
  rw [← crown_shift (by simp [Earlier]) (early_fee 0 3),
    show headColumn 0 (0+1) [] (fee 3) = bar 0 3 from bare_crown 3];rfl

theorem richFit : Fit 1 (forest [[(0,forest [bar 1 1])],bar 0 4]) := fit_cons.mpr ⟨richLine 0,fit_cons.mpr ⟨barLine (by decide : 0<2) 3,fit_empty _⟩⟩

theorem richSeal : Sealed [[]] (forest [[(0,forest [bar 1 1])],bar 0 4]) := sealRich 0 rfl (seal_bar _ _ _ _ (unmarked _ _ _) (seal_empty _))

theorem richClose : Closes [[]] (project 0 (forest [[(1,forest [bar 2 1])],bar 1 4])) (forest [[(0,forest [bar 1 1])],bar 0 4]) := by
  change Closes [[]] (project 0 (shift 0 1 (forest [[(0,forest [bar 1 1])],bar 0 4]))) (forest [[(0,forest [bar 1 1])],bar 0 4])
  rw [project_shift];exact sealed_close richSeal richFit.1

theorem richGT : forest [[(0,forest [bar 1 1])]] < (forest [[(0,forest [bar 1 1])],bar 0 4]) := by decide

theorem richPeels : Peels [[]] (forest [[(0,forest [bar 1 1])],bar 0 4]) (forest [[(0,forest [bar 1 1])],bar 0 4]) := by
  apply Peels.flat (P := [[(0,forest [bar 1 1])]]) (l := bar 0 3) (p := 0) (F := Tree.empty) _ (.inl rfl)
  apply Strips.done
  rintro ⟨P,c,d,r,_,f⟩
  have len := congrArg List.length r
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  obtain rfl := List.eq_nil_of_length_eq_zero (show P.length = 0 by omega)
  obtain rfl := (List.cons.inj r).1
  contradiction

theorem richDrops : Drops 0 (fee 3) 2 (forest [[(1,forest [bar 2 1])],bar 1 4]) (forest [[(1,forest [bar 2 1])],bar 1 4]) := by
  refine .inr ⟨?_,rfl⟩
  rintro ⟨V,t⟩
  generalize e : (forest [[(1,forest [bar 2 1])],bar 1 4]) = F at t
  cases t with
  | @bare _ P l h =>
    have c := (List.append_singleton_inj.mp (show [[(1,forest [bar 2 1])]] ++ [bar 1 4] = _ from Tree.node.inj e)).2
    rw [← c,amount_eq] at h
    exact (Bare.gt 3).not_ge h
  | @inner _ p P l H K f =>
    have c := (List.append_singleton_inj.mp (show [[(1,forest [bar 2 1])]] ++ [bar 1 4] = _ from Tree.node.inj e)).2
    have m : (p,H) ∈ bar 1 4 := by rw [c];simp
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2
    generalize a : (Tree.empty : Forest) = D at f
    cases f <;> simp [lastBit,Tree.empty] at a
end R5Z.HistPending
