import R5ZHistRunExecute
/-! 在任意一次成功读写后，真变动的严格次序和历史时点都是结论。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x i : ℕ} {A P R B : Stack} {a b c : Column} {D H G V E F : Forest} {s : List Key}
    {t : Patch} {K : Menu} {U : List Patch} {r : ColAddr}

structure Trace (A : Stack) (b : Column) (D : Forest) (U : List Patch) : Prop where
  moves : Schedule A b D (log A.length U) (finalBody A.length D U)
  stop : Current A b (finalBody A.length D U)
  each : ∀ t ∈ U, Write A b t ∧ Current A b t.before ∧ Fit (A.length+1) t.new ∧ Current A b (t.result A.length)

theorem schedule (h : Host A b) (d : Current A b D) (n : K.Pairwise (· < ·))
    (eq : exec A b K D = some U) (q : ∀ t ∈ U, Check A b t) : Trace A b D U := by
  induction K generalizing D U with
  | nil => simp only [exec_nil,Option.some.injEq] at eq;subst U;exact ⟨.nil,d,by simp⟩
  | cons s K ih =>
    obtain ⟨f,y⟩ := List.pairwise_cons.mp n
    rcases exec_cons eq with ⟨_,e⟩|⟨t,T,rfl,k,e⟩
    · exact ih d y e q
    obtain ⟨rfl,rfl,wr⟩ := tick_write k
    obtain ⟨p,u,j⟩ := wr.step h d (q _ List.mem_cons_self)
    have rest := ih u y e (fun a m => q _ (List.mem_cons_of_mem _ m))
    refine ⟨.more p ?_ rest.moves,rest.stop,?_⟩
    · intro a m
      obtain ⟨v,z,rfl⟩ := List.mem_map.mp m
      exact f _ (written e _ z).1
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨wr,d,j,u⟩
    exact rest.each _ m

theorem Trace.account (h : Host A b) (d : Current A b D) (lower : Local A (b::D.cols)) (tr : Trace A b D U) :
    Account A b D (log A.length U) (finalBody A.length D U) := by
  refine ⟨tr.moves,h.ear,h.active,tr.stop.cap,lower,d.closed,?_⟩
  intro e m
  obtain ⟨t,v,rfl⟩ := List.mem_map.mp m
  exact (tr.each _ v).2.2.2.closed

theorem Trace.stamp (tr : Trace A b D U) (m : t ∈ U) :
    history D (log A.length U) t.fee = t.result A.length :=
  tr.moves.at_key (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem Trace.later (tr : Trace A b D U) (m : t ∈ U) : t.new ≤ finalBody A.length D U := by
  have u := (tr.moves.between t.fee).2
  rw [tr.stamp m] at u
  exact (forest_prefix (t.starts _)).trans u

theorem Trace.checks (tr : Trace A b D U) (h : Host A b) (m : t ∈ U)
    (si : Siblings A.length t.new) (sw : Switch A.length (A.length+1) t.new) :
    Checks A.length (finalBody A.length D U) (A ++ [b]) t.new := by
  have o := (tr.each _ m).2.2.1.2
  exact row_checks h.sound o (costs o si sw (tr.later m) (early_head tr.stop.fit.2))

theorem Trace.projection (tr : Trace A b D U) (m : t ∈ U) (h : Host A b)
    (d : Current A b D) (lower : Local A (b::D.cols))
    (si : Siblings A.length t.new) (sw : Switch A.length (A.length+1) t.new)
    (inside : Interior (A.length+1) t.new) (src : Archive A.length D (log A.length U) A b t.fee t.read)
    (v : Place (A ++ [b]).length t.new B c F) (e : Exit (A ++ [b] ++ B) c i A.length)
    (u : Needed (A ++ [b] ++ B) c i A.length) (k : Eligible A.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound A.length D (log A.length U) (A ++ [b] ++ B) c i F := by
  obtain ⟨w,o,f,_⟩ := tr.each _ m
  have g : Action A b t.fee t.read t.new :=
    ⟨h.sound,w.key.1,w.key.2.1,w.key.2.2,w.read.formed o.fit.1,w.close⟩
  exact recover (tr.account h d lower) (List.prefix_refl _) g
    (fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩) src (tr.checks h m si sw)
    (masked _ _ (by simpa using f.2) (by simpa using inside)) v e u k

end R5Z.HistRun
