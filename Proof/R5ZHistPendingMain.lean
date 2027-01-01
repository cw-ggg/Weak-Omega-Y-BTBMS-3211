import R5ZHistPendingGraph
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem richFlatTop : attempt [] [] (forest [[(0,forest [bar 1 1])],bar 0 4]) [relKey 1 (forest [bar 1 1])] = some none := by
  apply from_tick _ (by simp)
  apply Tick.flat (P := []) (R := [bar 0 4]) (V := Tree.empty) (G := Tree.empty) _ _ le_rfl
  · refine ⟨⟨?_,by intro _ e;contradiction⟩,by rfl,?_,by rfl⟩
    · rw [port,if_neg (by simp [hit,priceRow,cutQuery,keys,nu])];simp [BT.g,rest,priceRow]
    have earlyOne : Early 0 [relKey 1 (forest [bar 1 1])] := by
      intro a m;rw [List.mem_singleton.mp m];exact ⟨forest [bar 0 1],rfl⟩
    have eq : History.crown 0 [] [relKey 1 (forest [bar 1 1])] [] = [(0,forest [bar 1 1])] := by
      apply (price_eq 1 _ _).mp
      rw [History.crown,List.length_nil,Nat.add_zero,head_relative (by decide) _ earlyOne,reply]
      simp [rest,priceRow,bill]
    rw [List.length_nil,eq];rfl
  exact .empty

/-- 实际候选和原生写回。首门保留整列，投影后严格增长，其余两门均不增长。 -/
theorem richRun :
    let F := (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4])
    let H := (forest [[(0,forest [bar 1 1])],bar 0 4])
    Phys.body (forest ([]::F.cols)) ⟨[],0⟩ = F ∧
    (∀ s ∈ menu 0 F, Table [[]] F s) ∧ Domain [] [] (Reach [] [] F) ∧
    ∃ t, execute [] [] F = some [t] ∧ Finished [] [] F [t] ∧ Write [] [] t ∧
      t.fee = fee 3 ∧ t.before = F ∧ t.kept = [[(0,forest [bar 1 1])]] ∧ t.read = (forest [[(1,forest [bar 2 1])],bar 1 4]) ∧ t.new = H ∧
      finalBody 0 F [t] = H ∧
      ¬ IsStd (forest ([]::F.cols)) := by
  intro F H
  have body : Phys.body (forest ([]::F.cols)) ⟨[],0⟩ = F := by rfl
  have tab : ∀ s ∈ menu 0 F, Table [[]] F s := fun _ m => richTable (menu_ok m)
  have dom := tableDomain richStart richEntrance rankedRich orderlyRich tab
  obtain ⟨t,a,w,p,v,g,r⟩ := richStep
  have e : execute [] [] F = some [t] := by
    have last : exec [] [] [[relKey 1 (forest [bar 1 1])]] H = some [] := by
      rw [exec_step,richFlatTop];rfl
    have tail : exec [] [] [fee 4,[relKey 1 (forest [bar 1 1])]] H = some [] := by
      rw [exec_step,richFlatFour];exact last
    change exec [] [] (menu 0 F) F = some [t]
    rw [richMenu,exec_step,a]
    change (exec [] [] [fee 4,[relKey 1 (forest [bar 1 1])]] (t.result 0)).bind
      (fun L => some (t::L)) = some [t]
    rw [r,tail];rfl
  obtain ⟨L,l,f⟩ := total richStart dom .start
  obtain rfl := Option.some.inj (l.symm.trans e)
  refine ⟨body,tab,dom,t,e,f,w,(tick_write (attempted a)).2.1,(tick_write (attempted a)).1,p,v,g,r,?_⟩
  intro std
  have st : StackAt (forest ([]::F.cols)) ⟨[],0⟩ [] := ⟨rfl,by simp⟩
  have y := execute_native (b := []) std st rfl (body.symm ▸ richStart.entry.closed)
  simp only [body,e,Option.some.injEq,List.cons_ne_nil] at y
end R5Z.HistPending
