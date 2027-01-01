import R5ZCantorLiftFrontierAll
import R5ZHullDescent
/-! Under the direct entrance test the actual return list suffices for a
    frontier evaluation. The evaluation agrees even in the case of rejection. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit returns Lift Crown)
open R5ZTipDescent (Entry Keeps returned)
variable {α β : Type} [LinearOrder α] {A : LiftRun α} {D : LiftRun β} {F : Face α}
  {P : Machine α β} {U : α → Prop} {x : α} {y : β}

theorem batch (A : LiftRun α) (D : LiftRun β) (P : Machine α β) (l : List α) :
    ∃ n, ∀ m ≥ n, R5ZTipDepth.Agree (past A D P m l) (limit A D P) l := by
  suffices r : ∃ n, ∀ m ≥ n, R5ZTipDepth.Agree (R5ZTipDepth.run A D P m) (limit A D P) l by
    obtain ⟨n,q⟩ := r
    exact ⟨n,fun m h z i => (if_pos i).trans (q m h z i)⟩
  induction l with
  | nil => exact ⟨0,fun _ _ _ i => False.elim (List.not_mem_nil i)⟩
  | cons z l ih =>
    obtain ⟨a,r⟩ := (R5ZOuterFuel.run_limit A D P).stable z
    obtain ⟨b,t⟩ := ih
    refine ⟨max a b,?_⟩
    intro n h w i
    obtain ⟨p,q⟩ := max_le_iff.mp h
    rcases List.mem_cons.mp i with rfl|j
    · exact r n p
    exact t n q _ j

theorem replay (a : Lift A D F.Fin) (s : A.stable x = true) (e : Entry F P x) :
    ∃ n, ∀ m ≥ n, propose A D P m (returns A P x) x = limit A D P x := by
  obtain ⟨n,b⟩ := batch A D P (returns A P x)
  refine ⟨n,fun m h => Eq.trans ?_ R5ZTipDepth.equation.symm⟩
  apply R5ZTipDepth.step_eq
  rw [R5ZTipDepth.stable s]
  intro z i
  have j := fun w q => (e w q).1
  exact ((R5ZHullDescent.unchanged a j (b m h)).1 _ i).trans (limit_agree a.drop P D (j z i)).symm

theorem trial_iff (a : Lift A D F.Fin) (k : Keeps A F) (o : Crown A F.Fin)
    (h : First (A.Level F 0) U x) (e : Entry F P x) :
    Trial A D P U x y ↔ limit A D P x = some y := by
  refine ⟨Trial.sound,fun t => ?_⟩
  obtain ⟨v,s⟩ := level_zero.mp h.live
  obtain ⟨n,r⟩ := replay a s e
  refine ⟨n,returns A P x,?_,(r n le_rfl).trans t⟩
  intro z m
  obtain ⟨i,b,l⟩ := returned k o a v s e m
  exact h.earlier _ (level_zero.mpr ⟨i,b⟩) l
end R5Z.Cantor.Queries.LiftRun.Frontier
