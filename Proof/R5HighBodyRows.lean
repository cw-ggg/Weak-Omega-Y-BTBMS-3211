import R5HighBodyEval
import R5HighUpTables

/-! 除第一表外，所有数据行共用同一切内程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighUp
open R5HighCuts (Slice)
noncomputable section
variable {B : Base} {K n : ℕ}

abbrev Rows (K n : ℕ) := ∀ i : Fin (n+6), i.val ≠ 0 → Atoms K (i.val+1)

variable (start : Code K 1) (R : Rows K n)

def bodies : Bodies K n where
  start := start
  empty := (R ⟨1,by omega⟩ (by simp)).body
  middle := (R ⟨2,by omega⟩ (by simp)).body
  positive h := (R (priceIndex h) (by simp [priceIndex])).body
  finish := (R (Fin.last (n+5)) (by simp)).body

theorem atStart : (bodies start R).tables 0 = start := by
  simp [Bodies.tables,bodies]

theorem atRow (i : Fin (n+6)) (h : i.val ≠ 0) :
    (bodies start R).tables i = (R i h).body := by
  by_cases a : i.val = 1
  · obtain rfl : i = ⟨1,by clear i h a; omega⟩ := Fin.ext a
    simp [Bodies.tables,bodies]
  by_cases b : i.val = 2
  · obtain rfl : i = ⟨2,by clear i h a b; omega⟩ := Fin.ext b
    simp [Bodies.tables,bodies]
  by_cases c : i.val < n+5
  · obtain ⟨j,e⟩ : ∃ j : Fin (n+2), i = priceIndex j :=
      ⟨⟨i.val-3,by omega⟩, Fin.ext (by simp only [priceIndex]; omega)⟩
    subst i
    exact Bodies.atPrice _ _
  obtain rfl : i = Fin.last (n+5) := Fin.ext (by simp only [Fin.val_last]; omega)
  exact Bodies.atEnd _

variable {start R} {z : Obj B} {T : Oracle K (n+6) B} {t : Time K B}
  {s : Slice B.H} (sol : Solves (bodies start R).tables z T)
  {i : Fin (n+6)} {h : i.val ≠ 0}
  (m : (R i h).Matches (earlier T i t) t z s)
include sol

theorem solves_start (t : Time K B) (x : Obj B) :
    T 0 t x ↔ start.eval (earlier T 0 t) (inputs (digits B t) x z) := by
  rw [sol,atStart]

theorem solves_inactive (h : i.val ≠ 0) (l : ¬(R i h).active.eval (earlier T i t) (base t z))
    (x : Obj B) : ¬ T i t x := by
  rw [sol,atRow start R i h]
  exact (R i h).inactive l x

include m

theorem solves_data (x : Obj B) : T i t x ↔
    (∃ a, flag B a = x ∧ s.kept a) ∨ (∃ y, chosen B y = x ∧ s.selected y) := by
  rw [sol,atRow start R i h]
  exact (R i h).eval m x

theorem solves_flag (a : O B.H) : T i t (flag B a) ↔ s.kept a := by
  rw [sol,atRow start R i h]
  exact (R i h).eval_flag m a

theorem solves_chosen (x : Obj B) : T i t (chosen B x) ↔ s.selected x := by
  rw [sol,atRow start R i h]
  exact (R i h).eval_chosen m x

theorem solves_accept (a : O B.H) : T i t (flag B a) ↔ s.accept (fun b => T i t (flag B b)) a := by
  rw [show (fun b => T i t (flag B b)) = s.kept from funext fun b => propext (solves_flag sol m b)]
  exact (solves_flag sol m a).trans (s.solved a)

end
end R5HighBody
