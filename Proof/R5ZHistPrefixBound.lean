import R5ZHistPrefixClip
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 实位上界只需闭合。未要求保留段为空、全裸、首次触界只在外层或整段不过界。 -/
theorem projectBound (base : w ≤ g.x) (pos : j.x = g.x+1) (same : j.s = g.s) (er : Early w g.s)
    (gap : Gap w 1 A B) (form : Formed H) (se : Sealed B H)
    (fin : Finish A (project w H) K) (closed : Sealed A D) (raw : beta j H ≤ shift w 1 D) :
    beta g K ≤ D := by
  rcases crop w form with ⟨U,rfl⟩|⟨J,hit⟩
  · rw [project_shift] at fin
    obtain rfl := fin.elim id (fun cl => close_same cl (sealed_close (gap.seal.mp se) (formed_back form)))
    rw [betaShift base pos same er] at raw
    exact le_of_not_gt fun e => raw.not_gt ((shift_lt_shift _ _).mpr e)
  rw [hit.project] at fin
  rcases firstCut (rootSync base pos same er) hit fin with k|k
  · have y := (project_le _ _ _).mpr raw
    rw [k.project] at y
    exact (beta_le _ _).trans (fin.elim (fun t => t.trans_le y) (fun cl => (cl.le_iff closed).mpr y))
  exact le_of_not_gt fun e => (k.trans raw).not_gt ((shift_lt_shift _ _).mpr e)

end R5Z.HistPrefix
