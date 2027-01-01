import R5ZHZYScanPanel
/-! 以真实出现的坐标给出统一阈词。对照 R5WPricesSchedule、R5WPricesPanel。 -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace R5ZHZYScan.Times
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WPrices (Reads col normal bare_word zero_word)
open R5ZHZYCover.Price.Shape
open R5WChart (Rows Longer)
noncomputable section
variable {U A C K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : Nat} [LinearOrder A] [LinearOrder C] [LinearOrder K] {z : A}
  {B : Rows H} {c : B.Occ → Block m b (O H)}
  {D : R5WCode.Decoder 1} {f : Old V → Num V → A} {r : Old V} {i : Num V}

structure Rate (R : RawModel (Tests V)) (c : B.Occ → Block m b (O H)) (z : A) where
  full : B.Occ → Num V → WithBot A
  positive : ∀ x, ↑z < full x R.zero
  compare : ∀ x y, c x < c y ↔ Diff (full x) (full y)
  same : ∀ x y, c x = c y ↔ full x = full y

namespace Rate
variable (a : Rate R c z) (names : BareRun.Named H)

def threshold (e : Cut c) :=
  if h : ∃ x, e = paid c x true then a.full h.choose
  else if t : ∃ k, ∃ l, e = bare c k l true then R5WPrices.bare z t.choose else R5WPrices.bare z R.one

theorem right (x : B.Occ) : a.threshold (paid c x true) = a.full x := by
  have h : ∃ y, paid c x true = paid c y true := ⟨x,rfl⟩
  rw [threshold,dif_pos h]
  apply (a.same ..).mp
  have s := h.choose_spec
  exact le_antisymm (le_of_not_gt fun l => ((paid_lt ..).mpr (.inl l)).ne s)
    (le_of_not_gt fun l => ((paid_lt ..).mpr (.inl l)).ne s.symm)

include names in
theorem empty_at (k : Num V) (l : Longer H k) : a.threshold (bare c k l true) = R5WPrices.bare z k := by
  have h : ∃ j, ∃ g, bare c k l true = bare c j g true := ⟨k,l,rfl⟩
  rw [threshold,dif_neg (by rintro ⟨_,e⟩;exact ((high_bare ..).trans (low_paid ..)).ne e),dif_pos h]
  apply congrArg (R5WPrices.bare z)
  obtain ⟨g,s⟩ := h.choose_spec
  apply (R5WPool.cast_order R names).injective
  exact le_antisymm (le_of_not_gt fun v => ((bare_lt ..).mpr (.inl v)).ne s)
    (le_of_not_gt fun v => ((bare_lt ..).mpr (.inl v)).ne s.symm)

theorem first_at : a.threshold (first c) = R5WPrices.bare z R.one := by
  rw [threshold,dif_neg (by rintro ⟨_,e⟩;exact ((fm ..).trans (low_paid ..)).ne e),
    dif_neg (by rintro ⟨_,_,e⟩;exact (low_bare ..).ne e)]
theorem high (k : Num V) (x : B.Occ) : Diff (R5WPrices.bare z k) (a.full x) := by
  refine ⟨R.zero,fun _ l => ((R5WBlocks.zero_le R _).not_gt l).elim,lt_of_le_of_lt ?_ (a.positive x)⟩
  unfold R5WPrices.bare;split
  · exact le_rfl
  exact bot_le

include names in
theorem rise (i j : Cut c) (g : Gate i) (h : Gate j) (l : i < j) :
    Diff (a.threshold i) (a.threshold j) := by
  rcases h with rfl|⟨k,t,rfl⟩|⟨x,rfl⟩
  · exact (l.not_ge (bottom _ _)).elim
  · rw [a.empty_at names]
    rcases g with rfl|⟨u,b,rfl⟩|⟨y,rfl⟩
    · rw [a.first_at,R5WFreeze.one R names]
      exact R5WPrices.bare_lt _ ((R5WPool.cast_order R names).lt_iff_lt.mp t)
    · rw [a.empty_at names]
      exact R5WPrices.bare_lt _ ((R5WPool.cast_order R names).lt_iff_lt.mp
        (((bare_lt _ _ _ _ _ _ _).mp l).resolve_right fun e => e.2.false))
    exact (l.not_ge ((high_bare ..).trans (low_paid ..)).le).elim
  rw [a.right]
  rcases g with rfl|⟨u,b,rfl⟩|⟨y,rfl⟩
  · rw [a.first_at]; exact a.high _ _
  · rw [a.empty_at names];exact a.high _ _
  rw [a.right]
  exact (a.compare ..).mp (((paid_lt c _ _ _ _).mp l).resolve_right fun e => e.2.false)

include names in
theorem bare_due (i : Num V) : a.threshold (bareDue c i) = R5WPrices.bare z (R.S i) := by
  have eq : bump H i = R.S i := by
    have h (j) : j < bump H i ↔ j < R.S i := by
      rw [← (R5WPool.cast_order R names).lt_iff_lt,bump_cast,lt_next_iff,
        (R5WPool.cast_order R names).le_iff_le,R5WBlocks.lt_next]
    exact le_antisymm (le_of_not_gt fun l => ((h _).mp l).false) (le_of_not_gt fun l => ((h _).mpr l).false)
  unfold bareDue
  split
  · rw [a.empty_at names,eq]
  next t =>
    rw [a.first_at]
    unfold Longer at t
    rw [eq,← R5WFreeze.one R names,(R5WPool.cast_order R names).lt_iff_lt] at t
    exact congrArg (R5WPrices.bare z) (le_antisymm ((R5WBlocks.next R).mpr
      ((R5WBlocks.lt_next R).mpr (R5WBlocks.zero_le R _))) (not_lt.mp t))

variable {L : Layout c} {q : Rising c} {T : Cut c → Fibre H K S}
  (d : Panel R L q T A C)
  (full : ∀ x, a.full x = normal R D H f x.val.1 (R.S x.val.2))

include full in
theorem due_eq (names : BareRun.Named H) (l : i < B.len r)
    (h : Reads R D (col R H r) (f r) (B.len r)) (b : ∀ t < B.clear r, f r t = z) :
    a.threshold (due c r i) = normal R D H f r (R.S i) := by
  unfold Times.due
  split
  · rw [a.right,full]
  next m =>
    have q : i < B.clear r := by
      refine lt_of_not_ge fun v => m ⟨?_,(R5WKeys.num_order names _ _ R.less).mpr l⟩
      exact (@not_lt _ (numOrder H) _ _).mp (mt (R5WKeys.num_order names _ _ R.less).mp v.not_gt)
    rw [a.bare_due names]
    exact (bare_word (h.short ((R5WBlocks.next R).mpr l))
      (fun t u => b _ (((R5WBlocks.lt_next R).mp u).trans_lt q))).symm

def prices (e : Cut c)
    (read : ∀ r, (T e).member r → Reads R D (col R H r) (f r) (B.len r))
    (bareAt : ∀ r, (T e).member r → ∀ t < B.clear r, f r t = z)
    (cell : ∀ r, (T e).member r → ∀ i, ∀ q : O H ×ₗ A, d.cell r i = ↑q → (ofLex q).2 = f r i)
    (edge : ∀ r, (T e).member r → ∀ q : O H ×ₗ A, d.cell r (B.len r) = ↑q →
      e ≤ middle _ ∧ z < (ofLex q).2)
    (eq : ∀ x, a.full x = normal R D H f x.val.1 (R.S x.val.2)) : Times.Prices d e where
  word := a.threshold
  rise := a.rise d.names
  outside := by
    intro g r h i l q t
    change B.len r = i at l
    subst i
    obtain ⟨u,y⟩ := edge r h q t
    have small (k : Num V) : R5WPrices.bare z k R.zero < ↑(ofLex q).2 := by
      unfold R5WPrices.bare; split
      · exact WithBot.coe_lt_coe.mpr y
      exact WithBot.bot_lt_coe _
    rcases g with rfl|⟨k,b,rfl⟩|⟨x,rfl⟩
    · rw [a.first_at]; exact small _
    · rw [a.empty_at d.names]; exact small _
    exact (u.not_gt (low_paid ..)).elim
  advance := by
    intro r h i _ l q t
    change i < B.len r at l
    change ∃ w k, Push w (a.threshold (due c r i)) _ k ∧ _
    rw [cell _ h i q t,a.due_eq eq d.names l (read r h) (bareAt _ h)]
    refine ⟨normal R D H f r i,_,((read _ h).short ((R5WBlocks.next R).mpr l)).push,?_,?_⟩
    · rintro rfl; exact zero_word ..
    rintro j rfl
    exact (a.due_eq eq d.names (((R5WBlocks.lt_next R).mpr le_rfl).trans l) (read _ h) (bareAt _ h)).symm
end Rate
end
end R5ZHZYScan.Times
