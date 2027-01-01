import R5ZStableCrownBTSuffix
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableInflate.Pure
variable {A : Stack} {b : Column} {M : Menu}

/-- 非空首件仅用低接程序“全早且末价纯或空”的返回分支。 -/
def LowSkip (x : ℕ) (b : Column) : Prop := b = [] ∨ ∃ p H l, b = (p,H)::l ∧
  (H = Tree.empty ∨ let u := keys ((priceRow x b).takeWhile (fun y => y.1 == p))
                    (∀ k ∈ u, early p k = true) ∧ ∃ a, u.getLast? = some a ∧ degree a = a.cols.length)

/-- 各键的正向高段为空或门关。反向要逐键给出完整的不写回证据。 -/
def GuardSkip (A : Stack) (b : Column) (D : Forest) : Prop :=
  ∀ s ∈ menu A.length D, (Allowed A.length b D s → top A.length s D.cols = []) ∧ Tick A b D s none

theorem skips_run (k : ∀ s ∈ M, Tick A b D s none) : exec A b M D = some [] := by
  induction M with
  | nil => rfl
  | cons s M ih =>
    have u : ∃ o, Tick A b D s o := ⟨_,k _ List.mem_cons_self⟩
    have z : attempt A b D s = some none := by
      rw [attempt,dif_pos u,← (k _ List.mem_cons_self).unique u.choose_spec (by simp)]
    rw [exec_step,z]
    exact ih (fun _ m => k _ (List.mem_cons_of_mem _ m))

theorem GuardSkip.run (g : GuardSkip A b D) : execute A b D = some [] :=
  skips_run (fun _ m => (g _ m).2)

theorem GuardSkip.cover (g : GuardSkip A b D) (m : s ∈ menu A.length D)
    (port : Allowed A.length b D s) (j : Protect.Port) :
    let V := forest (top A.length s D.cols)
    Protect.Protected j (A ++ [b]) V V := by
  rw [(g _ m).1 port];exact empty_fixed _ _

/-- 首笔以后，附件与余列双向均无写入。三个档次的根判据逐列同时保留。 -/
inductive Quiet : Stack → Stack → Prop where
  | nil {A : Stack} : Quiet A []
  | cons {A T : Stack} {b : Column} :
      mark (priceRow A.length b) = none → pureTop A.length b (forest T) = none →
      GuardSkip A b (PhysBT.body A.length T) → LowSkip A.length b →
      (∀ e ∈ b, Quiet (A ++ [b]) e.2.cols) → Quiet (A ++ [b]) T → Quiet A (b::T)

theorem guard_end (A : Stack) (b : Column) : GuardSkip A b (PhysBT.body A.length []) := by
  simp [GuardSkip,menu,PhysBT.body,Tree.cols]

theorem quiet_two (A : Stack) (p : ℕ) : Quiet A [bar p 2] := by
  refine .cons (unmarked _ _ _) ?_ (guard_end _ _) (.inr ⟨p,Tree.empty,_,rfl,.inl rfl⟩) ?_ .nil
  · simp [pureTop,unmarked,Tree.cols]
  intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

theorem root_menu : menu 0 (forest [lead,high 1]) = [key,key ++ [Tree.empty]] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (by decide +kernel)
  intro s
  unfold menu candidates
  rw [if_pos (by rfl),List.mem_mergeSort,List.mem_dedup]
  change s ∈ [key,key,key ++ [Tree.empty]] ↔ _
  simp

theorem inner_menu : menu 1 (forest [high 1]) = [key,key ++ [Tree.empty]] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (by decide +kernel)
  intro s
  unfold menu candidates
  rw [if_pos (by rfl),List.mem_mergeSort,List.mem_dedup]
  rfl

theorem root_guard : GuardSkip [] [] (forest [lead,high 1]) := by
  intro s m
  rw [show ([] : Stack).length = 0 from rfl,root_menu] at m
  rcases List.mem_cons.mp m with rfl|m
  · have off : ¬ Allowed 0 [] (forest [lead,high 1]) key :=
      fun a => a.2 (by decide +kernel) (by decide +kernel)
    exact ⟨fun y => (off y).elim,.skip (fun y => off y.1)⟩
  rw [List.mem_singleton.mp m]
  exact ⟨fun _ => by decide +kernel,.skip (fun y => (by decide +kernel :
    ¬ (bottom 0 (key ++ [Tree.empty]) [lead,high 1]).head? = some (History.crown 0 []
      (key ++ [Tree.empty]) (top 0 (key ++ [Tree.empty]) [lead,high 1]))) y.2)⟩

theorem child_guard : GuardSkip [ [] ] lead (forest [high 1]) := by
  intro s m
  rw [List.length_singleton,inner_menu] at m
  rcases List.mem_cons.mp m with rfl|m
  · have off : ¬ Allowed 1 lead (forest [high 1]) key := fun a =>
      (by decide +kernel : ¬port (priceRow 1 lead) key = true) a.1
    exact ⟨fun y => (off y).elim,.skip (fun y => off y.1)⟩
  rw [List.mem_singleton.mp m]
  refine ⟨fun _ => by decide +kernel,.flat (P:=[]) (R:=[]) (V:=Tree.empty) (G:=Tree.empty) ?_ ?_ le_rfl⟩
  · exact ⟨⟨by decide +kernel,fun _ => by decide +kernel⟩,by decide +kernel,by decide +kernel,by decide +kernel⟩
  change Closes _ (project 1 (shift 1 1 Tree.empty)) Tree.empty
  rw [project_shift];exact .empty

theorem quiet_high : Quiet [[],lead] [high 1] := by
  refine .cons (by decide +kernel) (by decide +kernel) (guard_end _ _) ?_ ?_ .nil
  · refine .inr ⟨1,_,_,rfl,.inr ⟨?_,Tree.empty,by decide +kernel,by decide +kernel⟩⟩
    change ∀ k ∈ [pureFee 1,Tree.empty], early 1 k = true
    simp only [List.forall_mem_cons];decide +kernel
  intro e m
  rcases List.mem_cons.mp m with rfl|m
  · exact quiet_two _ _
  rw [List.mem_singleton.mp m];exact .nil

theorem quiet_lead : Quiet [[]] [lead,high 1] := by
  refine .cons (by decide +kernel) (by decide +kernel) child_guard ?_ ?_ quiet_high
  · refine .inr ⟨0,_,_,rfl,.inr ⟨?_,pureFee 1,by decide +kernel,by decide +kernel⟩⟩
    change ∀ k ∈ [pureFee 1], early 0 k = true
    intro k m;rw [List.mem_singleton.mp m];decide +kernel
  intro e m;rw [List.mem_singleton.mp m];exact quiet_two _ _

/-- 正向先作空根最高档，再访问已经改写的后继。其余每根仅取实际无写入分支。 -/
def Inflate (E J : Forest) : Prop := RootTop E J ∧ J.cols.head? = some [] ∧
  Quiet [[]] J.cols.tail ∧ GuardSkip [] [] (PhysBT.body 0 J.cols.tail) ∧ LowSkip 0 []

/-- 逆低接首列和每个暂存行均不写入。逆保护按升序实际执行，最高档最后处理空根。 -/
def Deflate (J E : Forest) : Prop := J.cols.head? = some [] ∧ LowSkip 0 [] ∧
  execute [] [] (PhysBT.body 0 J.cols.tail) = some [] ∧ Quiet [[]] J.cols.tail ∧ UndoRoot J E

theorem forward (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (r : Inflate (decodeHead d) J) : Deflate J (decodeHead d) :=
  ⟨r.2.1,r.2.2.2.2,r.2.2.2.1.run,r.2.2.1,(root_back u h f r.1).1⟩

theorem pure_three : Inflate (decodeHead name) output ∧ Deflate output (decodeHead name) := by
  have i : Inflate (decodeHead name) output := ⟨both.1,rfl,quiet_lead,root_guard,.inl rfl⟩
  exact ⟨i,forward real_name stable_name finite_name i⟩
end R5ZStableCrownBT
