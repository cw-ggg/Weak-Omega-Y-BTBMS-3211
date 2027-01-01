import R5ZHistPrefixUpper
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem testMount (h : m.good g.x) (l : Column) (p : ℕ) (U : Forest) :
    (g.gate m).test (priceRow m.z l) (fee p (relKey m.z U)) = true ↔
    (g.gate m).test (priceRow m.z l) (fee p g.upper) = true ∧ mount m.z g.lo ≤ U ∧ U ≤ mount m.z g.upper := by
  rw [Nest.test,← rel_le m.z _ U,← rel_le m.z U _,g.real_lo h.1,g.real_hi h.1];rfl

theorem crossTest (h : Sync w 1 g j m v) (hit : Hit w H J) (fin : Finish A J K)
    (l : Column) (p : ℕ) (old : (j.gate v).test (priceRow v.z (move w 1 l))
      (fee (shiftVal w 1 p) (relKey v.z H)) = true) :
    (g.gate m).test (priceRow m.z l) (fee p (relKey m.z K)) = true := by
  rw [testMount h.right,h.upper,testShift h,← h.upper,h.mounted] at old
  rw [testMount h.left]
  have a : J ≤ K := fin.elim Eq.ge Closes.ext
  have r := old.2.1.trans ((project_le w H K).mp (hit.project.trans_le a))
  exact ⟨old.1,le_of_not_gt (fun e => r.not_gt ((shift_lt_shift w 1).mpr e)),hitUpper h hit fin old.2.2⟩

theorem crossedFloor (h : Sync w 1 g j m v) (hit : Hit w H J) (fin : Finish A J K)
    (l : Column) (p : ℕ) (old : (protect j n v.inner).cut H = some (shift w 1 F))
    (new : (protect g n m.inner).cut K = some F)
    (u : (g.gate m).test (priceRow m.z l) (fee p (relKey m.z K)) = true) :
    (j.gate v).test (priceRow v.z (move w 1 l)) (fee (shiftVal w 1 p) (relKey v.z H)) = true := by
  rw [testMount h.right,h.upper,testShift h,← h.upper,h.mounted,shiftedHi h]
  rw [testMount h.left] at u
  have a := (protect g n m.inner).mono u.2.1
  rw [(protect g n m.inner).stay (floorQuiet h.left n),(protect g n m.inner).stop new] at a
  have b := (protect j n v.inner).lower H
  rw [(protect j n v.inner).stop old] at b
  have y : J ≤ K := fin.elim Eq.ge Closes.ext
  exact ⟨u.1,(shift_le_shift_D3 w 1 a).trans b,(project_le _ _ _).mp (hit.project.trans_le (y.trans u.2.2))⟩

/-- 内价先截与整槽截之间，只需区分是否保留原首遇。 -/
theorem hitSlot (h : Sync w 1 g j m v) (hit : Hit w H J) (fin : Finish A J K)
    (l : Column) (p : ℕ)
    (ih : ∀ Y, (protect j n v.inner).cut H = some Y → Hit w Y J ∨
      ∃ B, Y = shift w 1 B ∧ (protect g n m.inner).cut K = some B)
    (Y : Forest) (u : (inside j v (protect j n v.inner) (move w 1 l) (shiftVal w 1 p)).cut H = some Y) :
    Hit w Y J ∨ ∃ B, Y = shift w 1 B ∧ (inside g m (protect g n m.inner) l p).cut K = some B := by
  rw [paid n h.right] at u
  split at u
  · next old =>
      obtain rfl := Option.some.inj u
      exact .inr ⟨_,h.mounted,by rw [paid n h.left,if_pos (crossTest h hit fin l p old)]⟩
  next notTest =>
    rcases ih Y u with t|⟨B,rfl,y⟩
    · exact .inl t
    exact .inr ⟨B,rfl,by rw [paid n h.left,if_neg (mt (crossedFloor h hit fin l p u y) notTest),y]⟩
end R5Z.HistPrefix
