import R5ZHistPendingSource
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- 精确消去上游 Pending 的 Raw 分量。 -/
theorem pendingRaw (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : Inside A b D) (r : Reach A b D (t.fee::M) t.before)
    (w : Write A b t) (m : s ∈ M) (u : Draw A.length b s (t.result A.length) P R V)
    (fin : Closes (A ++ [b]) (project A.length V) G) (gt : forest P < G) :
    Raw (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read s := by
  obtain ⟨o,e,g,_,min⟩ := r.state start en rank ord
  obtain ⟨ch,_,_⟩ := e.advance start.host o w
  obtain ⟨pull,cur,_⟩ := w.step start.host o ch
  have lo := border start.host w cur.fit (after_ranked start.host w o g)
  have k := menu_ok (r.list.1 (List.mem_cons_of_mem _ m))
  have l := (List.pairwise_cons.mp r.list.2).1 _ m
  have base := inherited start en rank ord old r _ List.mem_cons_self s (List.mem_cons_of_mem _ m) l _ _ _ w.read
  exact sourceRaw start.host o w lo cur (min.trans pull.undo.grow.le) l k base u fin gt

/-- 恢复旧接口的可选静态附加检查。主定理 tableTotal 不使用此项。 -/
theorem pending (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : Inside A b D)
    (off : mark (priceRow A.length b) = none → ∀ Q ∈ menu A.length D, ∀ s ∈ menu A.length D, Q < s →
      ∀ U a, s = U ++ [a] → positivePure a = true → rest (priceRow A.length b) s ≠ []) : Pending A b D := by
  intro t M r w s m P R V G u fin gt
  have v := pendingRaw start en rank ord old r w m u fin gt
  by_cases e : mark (priceRow A.length b) = none
  · exact ordinaryHigher v (off e _ (r.list.1 List.mem_cons_self) _ (r.list.1 (List.mem_cons_of_mem _ m))
      ((List.pairwise_cons.mp r.list.2).1 _ m))
  exact markedHigher (r.state start en rank ord).1 w v e
end R5Z.HistPending
