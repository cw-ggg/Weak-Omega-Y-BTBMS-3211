import R5ZFullPairRankLetter
/-! 外层仅读两条实头的返回值。两侧各自的固定点资格足以保证原字复原。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5ZFullPairRank
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZHeadWF (yFace bFace)
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)
open R5ZStableSeeds (send back)
open Weak (Word)

variable {x d : Word} {k : ℕ} {p : Bool} {r : Forward} {s : Backward}

theorem exchange {y : BTBMS.Forest} (a : Fixed Y x) (b : Fixed B y)
    (h : Across (fun u v => send r u = some v ∧ back s v = some u)
      (Codec.words.read x).term (Codec.forests.read y).term) :
    fromY (toB r) x = some y ∧ fromBT (toB r) (toY s) y = some x := by
  obtain ⟨u,U,_⟩ := Y.fixed a
  change u.val.val = x at U
  subst x
  obtain ⟨v,V,_⟩ := B.fixed b
  change v.val.val = y at V
  subst y
  have e : checkY (Heads.letterY (toB r)) u.val.val = some v.val.val := by
    rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨u,rfl⟩)]
    exact Codec.forests_ok.apply_move (z:=v) (h.sub fun _ _ t => t.1)
  exact ⟨e,checked.mpr ⟨Codec.words_ok.apply_move (z:=u) (h.reverse.sub fun _ _ t => t.2),e⟩⟩

theorem Single.outer (a : Single x d) (e : r d = some (headB k p)) (f : s (headB k p) = some d) :
    fromY (toB r) x = some (target k p) ∧ fromBT (toB r) (toY s) (target k p) = some x := by
  apply exchange a.fixed (fixedB k p)
  rw [atom Codec.words_ok a.fixed,atom Codec.forests_ok (fixedB k p)]
  exact .entry ⟨a.send e,a.back f⟩

open R5ZYLiftPosition (sourceAt block point point_word actual_entry actual_head)

theorem single (p : Bool) : Single (sourceAt p.toNat) (block p.toNat) := by
  obtain ⟨a,b,_⟩ := actual_entry p
  obtain ⟨_,h,j⟩ := actual_head p
  rw [←point_word]
  refine ⟨?_,b,h,j,by cases p <;> rfl⟩
  rw [Fixed,y_score,←OmegaY.Normalization.generated_rank];exact a.2

theorem outer (e : r (block p.toNat) = some (headB 0 p)) (f : s (headB 0 p) = some (block p.toNat)) :
    fromY (toB r) (sourceAt p.toNat) = some (target 0 p) ∧
    fromBT (toB r) (toY s) (target 0 p) = some (sourceAt p.toNat) := (single p).outer e f

theorem diagonal (k : ℕ) : ∃ d, Single (R5ZYLiftPosition.b (k+2)) d ∧
    d.length = k+3 ∧ block 1 <+: d ∧ ∀ (r : Forward) (s : Backward),
    r d = some (headB k true) → s (headB k true) = some d →
    fromY (toB r) (R5ZYLiftPosition.b (k+2)) = some (target k true) ∧
    fromBT (toB r) (toY s) (target k true) = some (R5ZYLiftPosition.b (k+2)) := by
  obtain ⟨d,j,m,l,_,_,z,t,h,_⟩ := R5ZYLiftPosition.all_calls (n:=k+2) (by omega)
  have a : Single (R5ZYLiftPosition.b (k+2)) d := by
    refine ⟨?_,j,t,h,z⟩
    rw [Fixed,R5ZYLiftPosition.b,y_score,←OmegaY.Normalization.generated_rank]
    exact (R5ZYLiftPosition.epsilon (n:=k+2) (by omega)).2
  exact ⟨d,a,m,l,fun _ _ e f => a.outer e f⟩
end R5ZFullPairRank
