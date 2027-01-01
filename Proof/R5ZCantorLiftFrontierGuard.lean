import R5ZCantorLiftFrontierDecide
import R5ZEvenTermFamily
/-! A check on the actual list of calls. Every successful read of an allowed
stable head must make only finite calls below that head in the original order. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine inner)
variable {X Z : Type} [LinearOrder X] {F : Face X} {N : Names X}
  (A : LiftRun X) (f : Recognizer F) (P : Machine X Z)

def guarded : Machine X Z := { P with
  read := fun x => if descends A f P x then P.read x else none }

theorem guarded_read (x : X) : (guarded A f P).read x =
    if descends A f P x then P.read x else none := rfl

theorem guarded_initial (c : F.c.Correct N) : R5ZTipDescent.Initial A F (guarded A f P) := by
  intro x h s z m
  rw [inner,guarded_read] at m
  by_cases e : descends A f P x = true
  · rw [if_pos e] at m
    exact (descends_iff A f c P x).mp e (level_zero.mpr ⟨h,s⟩) z m
  rw [if_neg e] at m;contradiction

theorem guarded_eq (c : F.c.Correct N) (h : R5ZTipDescent.Initial A F P) : guarded A f P = P := by
  have r : (fun x => if descends A f P x then P.read x else none) = P.read := by
    funext x;rw [if_pos ((descent_iff A f c P).mpr h x)]
  unfold guarded;rw [r]

theorem guarded_sub : Self.Extends (guarded A f P) P := by
  refine ⟨rfl,rfl,?_,fun _ _ e => e,fun _ _ => le_rfl⟩
  intro x t r
  rw [guarded_read] at r
  split at r
  · exact r
  contradiction

theorem guarded_ext (c : F.c.Correct N) {U : Machine X Z} (i : R5ZTipDescent.Initial A F U)
    (e : Self.Extends U P) (b : P.fuel = U.fuel) : Self.Extends U (guarded A f P) := by
  refine ⟨e.src,e.dst,?_,e.write,e.fuel⟩
  intro x t r
  have u := e.read _ _ r
  have d : inner P x = inner U x := by rw [inner,inner,r,u,e.src,b]
  have h : descends A f P x = true := by
    rw [descends,d];exact (descent_iff A f c U).mpr i x
  rw [guarded_read,if_pos h,u]

theorem guarded_needed (c : F.c.Correct N) (D : LiftRun Z)
    (r : ∀ x, A.Level F 0 x → ∃ n y, R5ZTipDepth.run A D (guarded A f P) n x = some y) :
    R5ZTipDescent.Initial A F P := by
  intro x h s
  obtain ⟨n,y,e⟩ := r x (level_zero.mpr ⟨h,s⟩)
  apply (descends_iff A f c P x).mp _ (level_zero.mpr ⟨h,s⟩)
  by_contra b
  have q : (guarded A f P).read x = none := by rw [guarded_read,if_neg b]
  rw [R5ZSelfTerm.unread s q n] at e;contradiction
end R5Z.Cantor.Queries.LiftRun.Frontier
