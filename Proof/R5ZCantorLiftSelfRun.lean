import R5ZCantorLiftSelfExtend
/-! The two conversions, including the forward check of the reverse candidate. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace R5Z.Cantor.Queries.LiftRun.Self
open R5ZTipDepth (forward backward)
open R5ZTipStruct (Ext)
open R5ZSelfReadY (original w)
open R5ZSelfPassBT (B₀ H)
open R5ZOuterFuel (Approximates)

def toOrdinary (n : ℕ) := R5ZOuterFuel.Native.runY yPort bPort n
def toWeak (n : ℕ) := R5ZOuterFuel.Native.runBT yPort bPort n

theorem both (n : ℕ) : toOrdinary (n+1) original = some B₀ ∧ toWeak (n+1) B₀ = some original := by
  let r := R5ZTipDepth.run yRun bRun (forward yPort bPort) n
  let s := R5ZTipDepth.run bRun yRun (backward bPort yPort) n
  obtain ⟨i,j⟩ := crossing r s
  have l : yRun.stable w = true := source.stable
  have t := target.stable
  apply Full.raw source target
  · change yRun.step bRun (R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r) r w = some H
    rw [step,if_pos l,i];simp [t]
  change bRun.step yRun (R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s) s H = some w
  rw [step,if_pos t,j];simp [l]

theorem pair {α β : Type} {p q : α → Option β} (h : Ext p q) :
    Approximates (fun n => if n = 0 then p else q) q where
  graph x y := by
    refine ⟨fun e => ⟨1,e⟩,?_⟩
    rintro ⟨n,v⟩
    split at v
    · exact h _ _ v
    exact v
  grow n m l x y := by
    split <;> split <;> try exact fun i => i
    · exact h _ _
    omega

theorem retains (n : ℕ) : Ext (Tower.toOrdinary n) (toOrdinary n) ∧ Ext (Tower.toWeak n) (toWeak n) := by
  have a := pair (yExt.run yRun bRun n)
  have b := pair (bExt.run bRun yRun n)
  exact ⟨(R5ZOuterFuel.fromY a).grow 0 1 (by decide),(R5ZOuterFuel.fromBT a b).grow 0 1 (by decide)⟩

open R5ZYLiftPosition (b)

theorem nine (n : ℕ) : toOrdinary (n+1) [1,3,9] = some (R5ZFullPairRank.target 0 false) ∧
    toWeak (n+1) (R5ZFullPairRank.target 0 false) = some [1,3,9] := by
  obtain ⟨e,t⟩ := Tower.nine n
  exact ⟨(retains _).1 _ _ e,(retains _).2 _ _ t⟩

theorem children (n i : ℕ) : toOrdinary (n+1) (b i) = some (Tower.output i) ∧
    toWeak (n+1) (Tower.output i) = some (b i) := by
  obtain ⟨e,t⟩ := Tower.all n i
  exact ⟨(retains _).1 _ _ e,(retains _).2 _ _ t⟩

theorem seed (n k : ℕ) : toOrdinary (n+1) [1,k+3] = some (R5TriProbe.L k) ∧
    toWeak (n+1) (R5TriProbe.L k) = some [1,k+3] ∧ R5Translator.EqualRank [1,k+3] (R5TriProbe.L k) := by
  obtain ⟨e,t,l⟩ := Tower.seed n k
  exact ⟨(retains _).1 _ _ e,(retains _).2 _ _ t,l⟩
end R5Z.Cantor.Queries.LiftRun.Self
