import R5ZHistStartWitness
/-! 从原始实表到一笔确实发生的写回。 -/
set_option autoImplicit false
namespace R5Z.HistStart.Bare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem ready : Ready [] [] start := by
  refine ⟨⟨base,entrance,rank,store,pass,?_⟩,stack,?_⟩
  · intro s k P R V d
    obtain ⟨rfl,rfl,rfl,rfl⟩ := unique k d
    intro B c H i v _
    obtain ⟨_,_,rfl⟩ := position v
    exact empty_le_D3 _
  intro s m P R V d g x q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unique (menu_ok m) d
  refine ⟨?_,fun G cl => ?_⟩
  · have y : Protect.beta g Tree.empty = Tree.empty := le_antisymm (Protect.beta_le _ _) (empty_le_D3 _)
    change Closes [[]] (Protect.beta g Tree.empty) Tree.empty
    rw [y];exact .empty
  rw [projected cl,cutoff g x q];exact le_rfl

theorem listed : fee 3 ∈ menu 0 start := by
  have h : (start.cols.head?.bind fun a => PhysBT.parent (priceRow 1 a) 0) = some 0 := rfl
  rw [menu,if_pos h]
  have e : due (priceRow 1 (bar 0 3)) 2 = fee 3 := by rfl
  rw [← e]
  exact actual_key (B := []) (here 1 [] (bar 0 3) [bar 1 4])
    (p := 0) (h := Tree.empty) rfl (by rw [List.length_nil,Nat.add_zero,e];exact gt 2) (by rw [List.length_nil,Nat.add_zero,e];intro v m;rw [(List.mem_replicate.mp m).2];exact ⟨Tree.empty,rfl⟩)

theorem real_growth : ∃ t, execute [] [] start = some [t] ∧ t.fee = fee 3 ∧ t.new = raised ∧
    Finished [] [] start [t] ∧ Returns [] [] start (log 0 [t]) t.new := by
  obtain ⟨t,eq,f,y⟩ := grows ready listed draw (by exact Forest.empty_lt (by simp [raw,forest,Tree.empty]))
  obtain ⟨w,_,_⟩ := f.trace.each _ List.mem_cons_self
  have d := w.read
  rw [first eq] at d
  obtain ⟨s,_,_,u⟩ := unique ⟨w.key.2.1,w.key.2.2,w.key.1⟩ d
  exact ⟨_,eq,s,projected (u ▸ w.close),f,y⟩

end R5Z.HistStart.Bare
