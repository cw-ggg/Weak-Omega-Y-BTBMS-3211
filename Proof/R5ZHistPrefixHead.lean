import R5ZHistPrefixFront
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem clipOff (h : ¬ ahead g m (tokens a)) (n : ℕ) (R : Stack) :
    decodeRows (clipped g n m (board (a::R))) = Tree.empty := by
  rw [clipped,board,List.map_cons,trim_cons,if_neg h];rfl

theorem clipStop {Y : Fees Forest} (h : ahead g m (tokens a))
    (e : (line g m (protect g n m.inner)).cut (tokens a) = some Y) (R : Stack) :
    decodeRows (clipped g n m (board (a::R))) = forest [Protect.unpack Y] := by
  rw [clipped,board,List.map_cons,trim_cons,if_pos h]
  change decodeRows (finish (Series.run (fun t => line g t (protect g n t.inner)) (advance g) m) _) = _
  rw [Series.take (fun t => line g t (protect g n t.inner)) (advance g) (z := m) e];rfl

theorem clipSkip (h : ahead g m (tokens a))
    (e : (line g m (protect g n m.inner)).cut (tokens a) = none) (R : Stack) :
    decodeRows (clipped g n m (board (a::R))) = forest (a::
      (decodeRows (clipped g n (advance g m (tokens a)) (board R))).cols) := by
  rw [clipped,board,List.map_cons,trim_cons,if_pos h]
  change decodeRows (finish (Series.run (fun t => line g t (protect g n t.inner)) (advance g) m) _) = _
  rw [Series.skip (fun t => line g t (protect g n t.inner)) (advance g) (z := m) e,decodeCons];rfl

theorem hitCons (a : Column) (t : Hit w H J) :
    Hit w (forest (move w 1 a :: H.cols)) (forest (a::J.cols)) := by
  cases t with
  | here Q d F u W => exact .here (a::Q) d F u W
  | inside Q d i u W hit => exact .inside (a::Q) d i u W hit

theorem shiftHead (a : Column) (w : ℕ) (e : shift w 1 H ≤ J) :
    shift w 1 (forest (a::H.cols)) ≤ forest (move w 1 a :: J.cols) := by
  rw [Phys.shift_cols,List.map_cons,← PhysBT.shift_cols,board_le]
  exact List.cons_le_cons _ ((as_board _ _).mp e)
end R5Z.HistPrefix
