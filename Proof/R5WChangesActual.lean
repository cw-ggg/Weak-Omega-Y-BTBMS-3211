import R5WChanges
import R5WFreezeSelect

/-! Specialize to the actual registered two-pass table. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open R5WChart (grid)
open R5WFreeze R5WModelReview
variable {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, R5WLogic.Prices (L i))
  {I J : Type} [LinearOrder I] [LinearOrder J]
  {m : Nat} {D : R5WCode.Decoder m} {d : Num V → Num V} {Q : R5WHistory.Extra m}

/-- All names at once for the two change clauses, and the exact sender
conclusion on the same `execute` output. -/
theorem actual (src : R5WBranches.Source R D d) (pool : ∀ j, R5WBlocks.member M.toHeadData R d (u j))
    (test : ∀ j, (extra D ((edge m).and Q)).check R (d j)) :
    let S := R5WFreeze.setup R names ad k p h F adm W prices
    let B := W.scan (grid M) prices
    let v := view V (execute M S).choose
    let T := S.actual v
    ∀ panel : Panel R B T I J, (∀ t, Prices panel t) → PhysicalRow panel → Linked R B k T d →
      (∀ u e, Adjacent u e → ∀ b, Change (T u) (T e) b) ∧
      (letI := numOrder M.toHeadData
       letI := numBot (H := M.toHeadData) S.h
       ∀ a, S.kept v a (R5WChart.last _) → ∀ u e, Adjacent u e → ∀ x, S.picked v u x →
         (T u).name x = ↑a → (∃ b, (T e).leastBad S.D b ∧ b ≤ (T e).name x) → (T e).name x < ↑a →
         ∃ z, S.picked v e z ∧ (T e).name z = (T e).name x ∧
           (T e).key x < (T e).key z ∧ (T e).size x < (T e).size z) := by
  intro S B v T panel cost rows link
  have run := (execute M S).choose_spec.1
  exact ⟨change_all run cost,send run (R5WFreeze.same R names ad k p h F adm W prices)
    (R5WFreeze.first R names ad k p h F adm W prices) (p := p) rfl rows src pool test link⟩
end
end R5WChanges
