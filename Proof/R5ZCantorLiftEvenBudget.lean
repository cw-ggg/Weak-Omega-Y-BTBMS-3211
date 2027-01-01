import R5ZCantorLiftEvenRun
/-! Exact recursive budgets for stable heads whenever a two-step run succeeds. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 19000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZTipDepth (Machine inner grow success)
open R5ZEvenBT (table)
open R5ZFullPairRank (Single)
open R5ZSelfTerm (letter_none atom_none)
open R5ZHeadWF (yFace bFace)
open Heads (Forward Backward)
open Weak (Word)
open BTBMS (Forest)

def cost (k : ℕ) := if k = 0 then 1 else 2

theorem tight {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z}
    {x : X} {y : Z} {k : ℕ} (a : A.stable x = true) (c : (inner P x).length = k)
    (e : R5ZTipDepth.run A D P 2 x = some y) (m : ℕ) :
    R5ZTipDepth.run A D P m x = if cost k ≤ m then some y else none := by
  match m with
  | 0 => rw [if_neg (by unfold cost;split <;> decide)];rfl
  | 1 =>
    by_cases h : k = 0
    · have no := List.length_eq_zero_iff.mp (c.trans h)
      rw [if_pos (by simp [cost,h])]
      exact (Frontier.settled a (by simp [Frontier.ready,no])).trans (success.mpr ⟨2,e⟩)
    rw [if_neg (by simp [cost,h])]
    cases j : R5ZTipDepth.run A D P 1 x with
    | none => rfl
    | some z =>
      obtain ⟨_,_,s⟩ := (Frontier.Quiet.immediate a).mp j
      exact (h (c.symm.trans (congrArg List.length s.empty))).elim
  | n+2 => rw [if_pos (by unfold cost;split <;> omega)];exact grow (by omega) e

variable {k : ℕ}
theorem missingY {g : Forward} (h : Single (input k) (letter k)) (e : g (letter k) = none) :
    Heads.fromY g (input k) = none := by
  have d : yFace.dense (letter k) = some (letter k) := by
    apply Heads.weak_model.law.identity _ h.fin.1
    change ∀ t ∈ weak.support (letter k), _
    rw [h.support];simp
  have u : Heads.letterY g (letter k) [] = none :=
    letter_none (A:=Site.ySite) (D:=Site.bSite) (G:=bFace) h.tree d e []
  unfold Heads.fromY checkY
  split
  · exact atom_none Codec.words_ok weak_step h.fixed h.blocks h.support u _
  rfl

theorem missingB (g : Forward) {j : Backward} (e : j (R5ZEvenBT.head k) = none) :
    Heads.fromBT g j (table k) = none := by
  have h := target k
  have d : bFace.dense (R5ZEvenBT.head k) = some (R5ZEvenBT.head k) := by
    apply Heads.ordinary_model.law.identity _ h.real
    change ∀ t ∈ Queries.ordinary.support (R5ZEvenBT.head k), _
    rw [h.support];simp
  have u : Heads.letterB j (R5ZEvenBT.head k) [] = none :=
    letter_none (d:=R5ZEvenBT.head k) (A:=Site.bSite) (D:=Site.ySite) (G:=yFace) h.tree d e []
  have v : towardY (Heads.letterB j) (table k) = none :=
    atom_none Codec.forests_ok ordinary_step h.fixed h.blocks h.support u _
  rw [Heads.fromBT,checkBT,v];rfl

theorem Row.exact {more : Reader} (h : Row more k) (m : ℕ) :
    toOrdinary more m (input k) = (if cost k ≤ m then some (table k) else none) ∧
    toWeak more m (table k) = (if cost k ≤ m then some (input k) else none) := by
  obtain ⟨a,b,x,y⟩ := h.heads 0
  have f := tight (k:=k) h.native.stable (by rw [x,List.length_replicate]) a m
  have g := tight (k:=k) (target k).stable (by rw [y,List.length_replicate]) b m
  split
  · next le => rw [if_pos le] at f g;exact Full.raw h.native (target k) f g
  next lt =>
    rw [if_neg lt] at f g
    exact ⟨missingY h.native f,missingB (R5ZTipDepth.run yRun bRun (send more) m) g⟩
end R5Z.Cantor.Queries.LiftRun.Even
