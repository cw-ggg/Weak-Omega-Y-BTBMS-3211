import R5ZHistPrefixTrim
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 完整实位的首截交换。无需假设所搬运的体高或标准。 -/
theorem betaShift (base : w ≤ g.x) (pos : j.x = g.x+d) (same : j.s = g.s) (er : Early w g.s) (H : Forest) :
    beta j (shift w d H) = shift w d (beta g H) := by
  let n := max (sizeOf H) (sizeOf (shift w d H))
  have e (g : Port) (F : Forest) (l : sizeOf F ≤ n) :
      beta g F = decodeRows (clipped g n g.start (encode F)) := by rw [← beta_at g l,unpacked]
  rw [e j _ (le_max_right _ _),e g _ (le_max_left _ _),encode,PhysBT.shift_cols,encode,clipped,clipped]
  have h := rootSync base pos same er
  obtain ⟨P,a,b⟩ := trimShift h H.cols
  rw [a,b,finish,finish]
  have t := seriesShift (n := n) h P (fun u K => protectShift n u K)
  cases k : (firstPass g n g.start).cut (board P) <;>
    cases l : (firstPass j n j.start).cut (board (P.map (move w d))) <;>
    simp only [k,l,Option.getD_none,Option.getD_some,Option.map_some,Option.map_none,Option.some.injEq] at t ⊢
  · rw [decodeBoard,decodeBoard,Phys.shift_cols]
  · contradiction
  · contradiction
  exact t

theorem raisePort (g : Port) (d : ℕ) : ∃ j : Port, j.x = g.x+d ∧ j.s = g.s := by
  have e : Early (g.x+d) g.s := by
    intro a y
    obtain ⟨K,rfl⟩ := g.early a y
    exact ⟨_,(key_remount (Nat.le_add_right g.x d) K).symm⟩
  exact ⟨⟨g.x+d,g.front,g.upper,e,g.sorted,g.high⟩,rfl,rfl⟩
end R5Z.HistPrefix
