import R5ZHistGrowthRun
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 退出时余串各父严格早于根 0，故必在末槽。 -/
theorem exit_fee (e : Exit A (bar x n) i 0) : due (priceRow A.length (bar x n)) i = fee n := by
  obtain ⟨_,_,_,_,y,_⟩ := e
  have k : (priceRow A.length (bar x n)).drop (i+1) = [] := by
    by_contra ne
    obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ ne
    exact Nat.not_lt_zero _ (y a m)
  have l := List.drop_eq_nil_iff.mp k
  rw [due,cutQuery,List.take_of_length_le (by rwa [keys_length])];exact amount_eq _ _ _

theorem Ladder.body (h : Ladder x n R) : PhysBT.body x R = forest R := by
  have y : ∀ a ∈ R, PhysBT.below x a = true := by
    intro a m
    obtain ⟨P,T,e⟩ := List.mem_iff_append.mp m
    rw [(h.slot e).1]
    exact decide_eq_true (by omega : x ≤ x + P.length)
  have l := List.takeWhile_append_of_pos y (l₂ := [])
  rw [List.append_nil] at l
  exact congrArg forest (by simpa using l)

theorem Complete.frozen (u : Complete n k L) (tr : Trace [] [] D L) (old : Ladder 0 z R)
    (l : n ≤ z) (width : z+R.length = k) (v : Place 1 (forest R) B c F)
    (e : Exit ([[]] ++ B) c i 0) (ne : F ≠ Tree.empty) :
    F = shift 0 ([[]] ++ B).length (history D (log 0 L) (due (priceRow ([[]] ++ B).length c) i)) := by
  obtain ⟨T,lay,y⟩ := old.location v
  obtain ⟨rfl,sub⟩ := old.slot lay
  rw [Nat.zero_add,show B.length+1=1+B.length by omega] at sub
  rw [sub.body] at y
  have pos := List.length_pos_iff.mpr (show T ≠ [] by rintro rfl;exact ne y)
  rw [lay,List.length_append,List.length_cons] at width
  obtain ⟨t,m,r⟩ := u.covers (z+B.length) (by omega) (by omega)
  have stamp : history D (log 0 L) t.fee = t.result 0 := tr.stamp m
  rw [exit_fee e,← r.fee_eq,stamp,r.next,← unpack t.new,Phys.shift_cols,y]
  apply congrArg forest
  rw [List.length_append,List.length_singleton]
  have a := r.shape.mapped (1+B.length)
  rw [Nat.zero_add] at a
  exact sub.same a (by rw [List.length_map];have := r.length;omega)

/-- 包括初表及每笔新段，不需要 Needed 或 Eligible。 -/
theorem Complete.bound (u : Complete n k L) (tr : Trace [] [] D L) (old : Ladder 0 z R)
    (l : n ≤ z) (width : z+R.length = k) (v : Place 1 (forest R) B c F)
    (e : Exit ([[]] ++ B) c i 0) : PhysBT.Bound 0 D (log 0 L) ([[]] ++ B) c i F := by
  by_cases ne : F = Tree.empty
  · rw [ne];exact empty_le_D3 _
  exact (u.frozen tr old l width v e ne).le

theorem Ladder.restore (h : Ladder 0 n R) (ne : R ≠ []) :
    ∃ L, execute [] [] (forest R) = some L ∧ Finished [] [] (forest R) L ∧
      Complete n (n+R.length) L ∧ ∀ t ∈ L, Returns [] [] (forest R) (log 0 L) t.new := by
  obtain ⟨L,y,r⟩ := h.run ne (menu_order 0 (forest R)) (fun _ m => menu_ok m) (fun j l _ => h.keys j l (by omega))
  have f := (complete_local h.entry.1 h.entry.2 y).1
  refine ⟨L,y,f,r,?_⟩
  intro t m B c F i v e _ _
  obtain ⟨j,l,_,p⟩ := r.writes t m
  rw [← unpack t.new] at v
  exact r.bound f.trace p.shape (by omega) p.length v e

end R5Z.HistGrowth
