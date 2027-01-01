import R5ZHistLocalSuffix
/-! 同胞序涵盖复接后的整件，因而任意次写入都能重新取得边界。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem suffix_ranked (w : Write A b t) (ord : Ranked (A.length+1) t.before.cols) :
    Ranked (A.length+1) t.suffix.cols := by
  rw [w.tail,PhysBT.shift_cols] at ord
  exact ranked_unmove le_rfl (ranked_drop ord)

theorem suffix_move_cost (h : Host A b) (w : Write A b t) (ord : Ranked (A.length+1) t.before.cols)
    (e : t.suffix.cols.map (move (A.length+1) d) = P ++ c::R) (m : paysFirst c A.length) :
    tokens (priceRow (A.length+1+d+P.length) c) ≤ tokens (priceRow (A.length+1)
      (headColumn A.length (A.length+1) b t.fee)) := by
  obtain ⟨B,a,T,g,rfl,rfl,rfl⟩ := split_map e
  have y := suffix_cost h w ord g ((first_fixed d).mp m)
  rw [List.length_map,show A.length+1+d+B.length=A.length+1+B.length+d by omega,
    ← move_first_price h w.key.1 d]
  exact (price_shift_le (by omega) le_rfl _ _ _).mpr y

theorem result_ranked (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (n : Fit (A.length+1) t.new) (q : Check A b t)
    (ord : Ranked (A.length+1) t.before.cols) : Ranked (A.length+1) (t.result A.length).cols := by
  rw [Patch.result,Tree.cols,PhysBT.shift_cols]
  apply ranks_concat (write_ranked h w o n q w.read.selection ord) (ranked_move le_rfl (suffix_ranked w ord) _)
  intro U a R e y m B c V g k
  have r := rows_band n.2 (high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close n.2) U a R e
  have k0 := first_lt (row_at n.2 e).1 m
  have k1 := first_ge (test_below (high_iff.mp r).2) m
  have eq : y = A.length := by
    obtain ⟨B',d,T,_,_,rfl,_⟩ := split_map g
    obtain ⟨u,_,z⟩ := first_mapped k
    rw [shiftVal,e,List.length_append,List.length_cons] at z
    split at z <;> omega
  subst y
  have l := separate r (crown_below h.ear h.sorted w.key.1 w.key.2.1 U)
  rw [single_price (A.length+1+U.length),crown_price w.key.1] at l
  exact (suffix_move_cost h w ord g k).trans l.le

theorem ranks {M : Menu} (h : Host A b) (o : Current A b D) (ord : Ranked (A.length+1) D.cols)
    (run : exec A b M D = some L) (ck : ∀ t ∈ L, Check A b t) :
    Ranked (A.length+1) (finalBody A.length D L).cols ∧ ∀ t ∈ L,
      Ranked (A.length+1) t.before.cols ∧ SiblingAfter A.length b t ∧ Low A.length t := by
  induction M generalizing D L with
  | nil => simp only [exec_nil,Option.some.injEq] at run;subst L;exact ⟨ord,by simp⟩
  | cons s M ih =>
    rcases exec_cons run with ⟨_,y⟩|⟨t,T,rfl,k,y⟩
    · exact ih o ord y ck
    obtain ⟨rfl,rfl,w⟩ := tick_write k
    have q := ck t List.mem_cons_self
    obtain ⟨_,v,n⟩ := w.step h o q
    have b0 := after_ranked h w o ord
    obtain ⟨f,p⟩ := ih v (result_ranked h w o n q ord) y (fun _ m => ck _ (List.mem_cons_of_mem _ m))
    refine ⟨f,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨ord,b0,border h w v.fit b0⟩
    exact p u m

end R5Z.HistLocal
