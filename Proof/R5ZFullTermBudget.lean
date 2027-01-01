import R5ZFullTermInitial
namespace R5ZFullTerm
open R5ZTipDepth R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 1800000

/-- 稳定头已由统一深度 k+1 覆盖时，只需再付非稳定提升段的预算。 -/
theorem cover {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z}
    {H : X → Prop} {k : ℕ} (a : Closed A D P H)
    (s : ∀ x, A.stable x = true → enough A P (k+1) x = true)
    {x : X} (v : H x) : enough A P (A.budget x + (k+1)) x = true := by
  suffices ∀ n y, H y → A.budget y ≤ n → enough A P (n+(k+1)) y = true from this _ _ v le_rfl
  intro n
  induction n with
  | zero =>
    intro y w l
    cases t : A.stable y with
    | true => exact more (s y t) (by omega)
    | false =>
      apply enough_succ.mpr
      intro z m
      have := (smaller a w t m).2
      omega
  | succ n ih =>
    intro y w l
    cases t : A.stable y with
    | true => exact more (s y t) (by omega)
    | false =>
      rw [Nat.succ_add]
      apply enough_succ.mpr
      intro z m
      obtain ⟨u,h⟩ := smaller a w t m
      exact ih _ u (by omega)
theorem stableY (x : Word) (s : yRun.stable x = true) : enough yRun YMachine 2 x = true := by
  apply enough_succ.mpr
  rw [stable s]
  intro z i
  rw [callsY i]
  rfl

theorem stableB (x : Forest) (s : bRun.stable x = true) : enough bRun BMachine 1 x = true := by
  apply enough_succ.mpr
  rw [stable s]
  exact fun _ i => (callsB i).elim

def depthY (x : Word) := yRun.budget x + 2
def depthB (x : Forest) := bRun.budget x + 1

theorem enoughY {x : Word} (v : yFace.Fin x) : enough yRun YMachine (depthY x) x = true :=
  cover (D:=bRun) ⟨liftY,fun _ f t _ i => (initialY _ f t _ i).1⟩ stableY v

theorem enoughB {x : Forest} (v : bFace.Fin x) : enough bRun BMachine (depthB x) x = true :=
  cover (D:=yRun) ⟨liftB,fun _ f t _ i => (initialB _ f t _ i).1⟩ stableB v

theorem evalY {x : Word} (v : yFace.Fin x) {n : ℕ} (l : depthY x ≤ n) :
    eval yRun bRun YMachine n x = some (limit yRun bRun YMachine x) := by
  have h := more (enoughY v) l
  rw [eval,if_pos h,value h]

theorem evalB {x : Forest} (v : bFace.Fin x) {n : ℕ} (l : depthB x ≤ n) :
    eval bRun yRun BMachine n x = some (limit bRun yRun BMachine x) := by
  have h := more (enoughB v) l
  rw [eval,if_pos h,value h]
end R5ZFullTerm
