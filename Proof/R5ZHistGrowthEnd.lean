import R5ZHistGrowthReturn
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

private theorem at_end (l : ∀ t ∈ L, t.fee ≤ s) : history D (log 0 L) s = finalBody 0 D L := by
  induction L generalizing D with
  | nil => rfl
  | cons t L ih =>
    rw [log,List.map_cons,history_take _ _ _ (l _ List.mem_cons_self)]
    exact ih (fun u m => l _ (List.mem_cons_of_mem _ m))

/-- 末态只剩向零付全价的一列，恰为原生展开。 -/
theorem Complete.final (u : Complete n (n+R.length) L) (h : Ladder 0 n R) (ne : R ≠ [])
    (tr : Trace [] [] (forest R) L) : finalBody 0 (forest R) L = forest [bar 0 (n+R.length+2)] := by
  have p := List.length_pos_iff.mpr ne
  by_cases y : R.length = 1
  · have r : L = [] := List.eq_nil_of_length_eq_zero (by have := u.count;omega)
    rw [r,y,show n+1+2=n+3 by omega]
    exact congrArg forest (h.same (.step .nil) y)
  let j := n+R.length-2
  obtain ⟨t,m,r⟩ := u.covers j (by unfold j;omega) (by unfold j;omega)
  have all : ∀ a ∈ L, a.fee ≤ t.fee := by
    intro a ma
    obtain ⟨k,_,b,z⟩ := u.writes a ma
    rw [z.fee_eq,r.fee_eq];exact (strictMono_nat_of_lt_succ gt).monotone (by unfold j;omega)
  rw [← at_end all]
  have stamp : history (forest R) (log 0 L) t.fee = t.result 0 := tr.stamp m
  have l : t.new.cols.length = 1 := by have := r.length;unfold j at *;omega
  rw [stamp,r.next,← unpack t.new,r.shape.same (.step .nil) l,show j+1+3=n+R.length+2 by unfold j;omega]

theorem Ladder.native_result (h : Ladder 0 n R) (ne : R ≠ []) :
    ∃ L, execute [] [] (forest R) = some L ∧ Finished [] [] (forest R) L ∧ Complete n (n+R.length) L ∧
      (∀ t ∈ L, Returns [] [] (forest R) (log 0 L) t.new) ∧
      finalBody 0 (forest R) L = forest [bar 0 (n+R.length+2)] ∧
      IsStd (forest ([]::(finalBody 0 (forest R) L).cols)) := by
  obtain ⟨L,y,f,u,r⟩ := h.restore ne
  have e := u.final h ne f.trace
  exact ⟨_,y,f,u,r,e,by rw [e];exact bare_std _⟩

end R5Z.HistGrowth
