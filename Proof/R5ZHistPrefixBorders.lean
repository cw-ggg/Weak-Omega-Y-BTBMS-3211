import R5ZHistPrefixNames
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem bordersJoin (new : Borders x G) (tail : Borders x H) :
    Borders x (forest (G.cols ++ (shift (x+1) G.cols.length H).cols)) := by
  intro P c T eq p pay le
  change G.cols ++ _ = _ at eq
  rcases List.append_eq_append_iff.mp eq with ⟨W,r,y⟩|⟨W,r,y⟩
  · rw [PhysBT.shift_cols] at y
    obtain ⟨U,a,R,z,rfl,rfl,rfl⟩ := split_map y
    obtain ⟨q,f,l⟩ := first_mapped pay
    have m : q ≤ x := by unfold shiftVal at l;split at l <;> omega
    obtain ⟨D,t0⟩ := (tail _ _ _ z _ f m).image
    rw [r,List.length_append,List.length_map]
    apply clearOfImage (D := D)
    rw [← shiftTwice,t0,Phys.shift_cols,List.map_cons]
  cases W with
  | nil =>
    rw [List.append_nil] at r
    rw [← r]
    exact clearOfImage (D := H) (cols_inj y.symm)
  | cons a W =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    obtain ⟨D,t0⟩ := (new _ _ _ r _ pay le).image
    have len := congrArg List.length r
    rw [List.length_append] at len
    apply clearOfImage (D := forest (D.cols ++ (shift (x+1) (c::W).length H).cols))
    rw [Phys.shift_cols,List.map_append,← PhysBT.shift_cols,← PhysBT.shift_cols,shiftTwice,t0,← len];rfl

theorem resultBorders (h : Host A b) (o : Current A b t.before) (ord : Orderly (A.length+1) t.before)
    (w : Write A b t) (fit : Fit (A.length+1) t.new) : Borders A.length (t.result A.length) := by
  apply bordersJoin (G := t.new) (H := t.suffix)
  · intro P c T e p pay le
    have t0 := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close fit.2
    have ge := first_ge (test_below (t0 _ _ _ e)) pay
    obtain ⟨D,r⟩ := rewind h o ord w e ((le_antisymm le ge) ▸ pay)
    exact clearOfImage r
  have y := ord.part (P := t.cut A.length b)
    (F := shift (A.length+1) (t.cut A.length b).length t.suffix) (by rw [w.tail])
  exact (Orderly.back le_rfl y).borders
end R5Z.HistPrefix
