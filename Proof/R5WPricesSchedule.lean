import R5WPricesWords

/-! One padded threshold per event. Equal prices have a unique reading. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges R5WChart Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : Nat} [LinearOrder A] (names : BareRun.Named H) (z : A)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder H (G i)}
  {B : Rows H} (W : Groups B L) (p : ∀ i, R5WLogic.Prices (L i))

def bare (k i : Num V) : WithBot A := if i < k then ↑z else ⊥

omit [Zero (Num V)] in
theorem bare_lt {i j : Num V} (l : i < j) : Diff (bare z i) (bare z j) := by
  refine ⟨i,fun t h => ?_,?_⟩
  · rw [bare,bare,if_pos h,if_pos (h.trans l)]
  rw [bare,bare,if_neg (lt_irrefl _),if_pos l]; exact WithBot.bot_lt_coe _

theorem bare_push (k : Num V) : Push (bare z k) (bare z (R.S k)) z k := by
  have b := (R5WBlocks.lt_next R (i := k)).mpr le_rfl
  refine ⟨fun t l => ?_,if_pos b,fun t l => (if_pos (l.trans b) : bare z (R.S k) t = _).ge,
    fun t l => if_neg ((R5WBlocks.next R).mpr l).not_gt⟩
  rw [bare,bare,if_pos l,if_pos (l.trans b)]

structure Paid (W : Groups B L) (z : A) where
  full : B.Occ → Num V → WithBot A
  positive : ∀ x, ↑z < full x R.zero
  compare : ∀ x y, W.word x < W.word y ↔ Diff (full x) (full y)
  same : ∀ x y, W.word x = W.word y ↔ full x = full y

namespace Paid
variable {R W z} (a : Paid R W z)

def threshold (e : Event (W.source p)) :=
  if row _ e = 3 then
    if h : ∃ x, (W.source p).key x = key _ e then a.full h.choose else bare z R.one
  else if row _ e = 1 then
    if w : ∃ k, R5WClock.bare H n k = key _ e then bare z w.choose else bare z R.one
  else bare z R.one

theorem right (x : B.Occ) (b : Bool) : a.threshold p (paid _ x b) = a.full x := by
  have h : ∃ y, (W.source p).key y = key _ (paid (W.source p) x b) := ⟨x,rfl⟩
  rw [threshold,if_pos (by rfl),dif_pos h]
  exact (a.same _ _).mp ((R5WLogic.key_strict p).injective h.choose_spec)

theorem empty_at (k : Num V) (l : Longer H k) (b : Bool) :
    a.threshold p (empty _ k l b) = bare z k := by
  have h : ∃ i, R5WClock.bare H n i = key _ (empty (W.source p) k l b) := ⟨k,rfl⟩
  rw [threshold,show row _ (empty (W.source p) k l b) = 1 from rfl,if_neg (show (1 : Fin 5) ≠ 3 by decide),if_pos (by rfl),dif_pos h]
  apply congrArg (bare z)
  letI := numOrder H
  exact (R5WClock.bare_strict H n).injective h.choose_spec

theorem first_at : a.threshold p (first _) = bare z R.one := by
  rw [threshold,show row _ (first (W.source p)) = 0 from rfl,if_neg (show (0 : Fin 5) ≠ 3 by decide),if_neg (show (0 : Fin 5) ≠ 1 by decide)]

theorem high (k : Num V) (x : B.Occ) : Diff (bare z k) (a.full x) := by
  refine ⟨R.zero,fun _ l => ((R5WBlocks.zero_le R _).not_gt l).elim,lt_of_le_of_lt ?_ (a.positive x)⟩
  unfold bare;split
  · exact le_rfl
  exact bot_le

include names in
theorem rise (i j : Event (W.source p)) (g : Gate _ i) (h : Gate _ j) (l : i < j) :
    Diff (a.threshold p i) (a.threshold p j) := by
  rcases h with rfl|⟨k,t,rfl⟩|⟨x,rfl⟩
  · exact (l.not_ge (bottom _ _)).elim
  · rw [a.empty_at]
    rcases g with rfl|⟨u,b,rfl⟩|⟨y,rfl⟩
    · rw [a.first_at,R5WFreeze.one R names]
      exact bare_lt _ ((R5WPool.cast_order R names).lt_iff_lt.mp t)
    · rw [a.empty_at]
      exact bare_lt _ ((R5WPool.cast_order R names).lt_iff_lt.mp
        (((empty_lt _ _ _ _ _ _ _).mp l).resolve_right fun e => e.2.false))
    exact (l.not_ge (by_row _ (by simp [row,R5WChart.empty,paid,site])).le).elim
  rw [a.right]
  rcases g with rfl|⟨u,b,rfl⟩|⟨y,rfl⟩
  · rw [a.first_at]; exact a.high _ _
  · rw [a.empty_at];exact a.high _ _
  rw [a.right]
  exact (a.compare ..).mp (((W.paid_iff p _ _ _ _).mp l).resolve_right fun e => e.2.false)

include names in
theorem bare_due (i : Num V) : a.threshold p (bareDue _ i) = bare z (R.S i) := by
  have eq : bump H i = R.S i := by
    have h (j) : j < bump H i ↔ j < R.S i := by
      rw [← (R5WPool.cast_order R names).lt_iff_lt,bump_cast,lt_next_iff,
        (R5WPool.cast_order R names).le_iff_le,R5WBlocks.lt_next]
    exact le_antisymm (le_of_not_gt fun l => ((h _).mp l).false) (le_of_not_gt fun l => ((h _).mpr l).false)
  unfold bareDue
  split
  · rw [a.empty_at,eq]
  next t =>
    rw [a.first_at]
    unfold Longer at t
    rw [eq,← R5WFreeze.one R names,(R5WPool.cast_order R names).lt_iff_lt] at t
    exact congrArg (bare z) (le_antisymm ((R5WBlocks.next R).mpr
      ((R5WBlocks.lt_next R).mpr (R5WBlocks.zero_le R _))) (not_lt.mp t))
end Paid
end
end R5WPrices
