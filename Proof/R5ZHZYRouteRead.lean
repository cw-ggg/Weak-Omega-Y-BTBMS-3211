import R5ZHZYRouteRate
/-! 将首切真实占用和更早槽恢复为残块的有效性与支持。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent Listed reply Attached Reaches)
open R5WChanges (Copy used query OnRoute)
open R5WCrossStep (Below depth)
open R5WReselectSend (Record Bill)
open R5WRender (entire originAt)
variable (X : Input H R d u m b) {W : X.E → Row H} (run : X.Done W)
  {x y f h : Old V} {z w s t v i j k r₀ : Num V}
variable {X} (ev : Evidence R H d) (a : Site X (i := i) z s v)
include a
open R5WKeys (stored lengthAt num_order)
theorem Site.cap : ∀ j < len R (head R z), stored R z j ≤ phys R z := by
  have b := (((X.src.inspect i).layer a.listed).2 _ a.bound (base_le R _ _)).1
  rw [a.lines _ (.inl rfl)] at b
  intro j l
  obtain ⟨_,lt,p,_⟩ := b.2.2 j l
  rw [stored,p.2];exact (R5WBlocks.next R).mpr lt

include run ev
theorem Site.residual (pick : (X.T W X.startCut).member x) (load : Load R H x z f) (lower : R5WFreeze.start R z ≤ k) :
    R5WRender.Valid R H x (entire R s (phys R z) k) ∧
      ∀ j, R5WRender.Layout R z k j (entire R s (phys R z) k) := by
  have q := ev.seen i s z a.pos a.listed a.attached a.valid.2.1 k
  have keep : R.zero < k ∨ R.right (get R (head R z) R.zero) ≠ R.zero := by
    by_cases h : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos h] at lower
      exact .inl ((R5WBlocks.next R).mp lower)
    exact .inr h
  refine ⟨?_,fun j => (q j).1⟩
  intro j l h
  obtain ⟨p,_,eq,r⟩ := (q R.zero).2 keep j l h
  rw [R5WRender.BoundAt,originAt,address_eq R load,eq]
  rcases lt_or_ge p (phys R z) with u|u
  · have b := (((X.src.inspect i).layer a.listed).2 _ a.bound (base_le R _ _)).1
    obtain ⟨c,w⟩ := X.earlierSlot run pick load a.lines
      ((X.src.simple i).simple a.listed a.bound) b.2.1 u le_rfl (r u)
    exact .inr ⟨c,p,rfl,w⟩
  exact .inl ((R5WBlocks.lt_next R).mpr u)

theorem Site.support (pick : (X.T W X.startCut).member x) (load : Load R H x z f) : R5WLinkPrices.Support R H x := by
  obtain ⟨valid,lay⟩ := a.residual run ev pick load le_rfl
  exact R5WLinkPrices.support_of_layout ev.laws X.checked.sound load valid lay

omit a run ev
variable (X) (cols : X.Columns W) {e : X.E}
include run cols in
theorem lowerAt (pick : (W X.startCut).take x) (load : Load R H x z f) (e : X.E) :
    R5WFreeze.start R z ≤ X.cursor e x := by
  obtain ⟨_,_,l,eq⟩ := X.loaded run x pick
  rw [← (Load.unique R l load).1,← eq]
  exact (X.panel run cols).later _ _
end Input
end
end R5ZHZYScan
