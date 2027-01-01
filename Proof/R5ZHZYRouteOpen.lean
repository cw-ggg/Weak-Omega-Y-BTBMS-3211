import R5ZHZYRouteScript
/-! 构造同母恒等表与异母公共表，比较有名孩子。 -/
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
open R5WCrossStep (Child Step Valid below_pr zero_load push_load inherit_slots)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
variable {a a₀ : O H} {q t₀ : Old V}
variable (ev : Evidence R H d) (cmp : Compares H R decoder d key) (price : R5WCrossSize.Priced R H r)
  (keep : (W X.terminal).keep a) (issue : Issued H a q)
open R5WRebase (scope limit Common Open SelfTable)
open R5WTerminal (Under Scale OriginSlot common_scale spelling)
open Classical
include run in
theorem scale (pick : (W X.startCut).take x) (hx : Under R H x a)
    (le : limit R H x ≤ w) (table : ∀ j ≤ w, get R i j = j) :
    ∃ r, Scale R H x a i w r := by
  have less (k b j c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a j c) (lt : k < j) : b < c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨rfl,rfl⟩
    · exact X.slot_lt run pick lt v w
    · exact hx k b v
    · exact (lt.asymm (R5WTerminal.slot_lt w)).elim
    exact lt.false.elim
  have unique (k b c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a k c) : b = c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨eq,rfl⟩
    · exact R5WFreeze.single R v w
    · exact ((R5WTerminal.slot_lt v).ne eq).elim
    · exact (R5WTerminal.slot_lt w).false.elim
    rfl
  let r := fun b => if h : ∃ k, OriginSlot R H x a k b then h.choose else R.S (limit R H x)
  have eq (k b) (v : OriginSlot R H x a k b) : r b = k := by
    have h : ∃ j, OriginSlot R H x a j b := ⟨k,v⟩
    rw [show r b = _ from dif_pos h]
    exact le_antisymm (le_of_not_gt fun t => (less _ _ _ _ v h.choose_spec t).false)
      (le_of_not_gt fun t => (less _ _ _ _ h.choose_spec v t).false)
  have bound (k b) (v : OriginSlot R H x a k b) : k ≤ limit R H x := v.elim (fun q => (R5WTerminal.slot_lt q).le) (fun q => q.1.le)
  refine ⟨r,fun k b v => by rw [eq _ _ v];exact ⟨table k ((bound _ _ v).trans le),(bound _ _ v).trans le⟩,?_⟩
  intro k b v c t
  rw [eq _ _ v]; unfold r;split
  · rename_i h
    exact lt_of_not_ge fun w => w.eq_or_lt.elim
      (fun e => t.ne (unique k _ _ v (e ▸ h.choose_spec))) (fun u => t.asymm (less _ _ _ _ h.choose_spec v u))
  exact (R5WBlocks.lt_next R).mpr (bound _ _ v)

include ev in
theorem opened {score : O H → Num V} {f' g' b z t : Num V}
    (h : R5WRebase.Increases R H x y score)
    (left : loc R (address R H x) = z) (right : loc R (address R H y) = t)
    (hx : col R (address R H x) < len R (word R (address R H x)))
    (hy : col R (address R H y) < len R (word R (address R H y)))
    (a : R5WRebase.Spelling R H x (X.cursor X.startCut x) f' (R.S b) score)
    (c : R5WRebase.Spelling R H y (X.cursor X.startCut y) g' (R.S b) score) :
    Open R decoder (X.T W X.startCut) (markHigh R H) z f' t g' b x y := by
  intro _ _ _
  have p := R5WRebase.columns_of_printed R ev.colors h a.body c.body X.ord
  rw [← left,← right]
  exact p.open_key R X.complete X.read (R5WRebase.Spelling.roots R X.complete ev.colors h a c) hx hy

structure OpenRows (W : X.E → Row H) (a : O H) (q : Old V) : Prop where
  self : ∀ x, Mother H q x → ∀ i j, i < lenAt R H x → j < lenAt R H x →
    ∀ f, SelfTable R H x f → Open R decoder (X.T W X.startCut) (markHigh R H) (scope R H x i) f (scope R H x j) f
      (limit R H x) (kid R H a x i) (kid R H a x j)
  pair : ∀ x y, Mother H q x → Mother H q y → ∀ i, i < lenAt R H x → i < lenAt R H y →
    ∀ f h b, Common R x y a f h b → Open R decoder (X.T W X.startCut) (markHigh R H) (scope R H x i) f (scope R H y i) h
      b (kid R H a x i) (kid R H a y i)

include run ev keep issue in
theorem openRows : X.OpenRows W a q := by
  have script := X.scripts run ev keep issue
  have mom (x) (h : Mother H q x) := X.receive run keep issue h
  have pos := ((Plan.request run.run _ _).mp keep).1
  have high (x) (h : Mother H q x) : Under R H x a := by
    have v := (mom _ h).2.2
    exact v
  have real (x) (h : Mother H q x) i (v : i < lenAt R H x) := transfer X run (mom x h) pos v
  constructor
  · intro x h i j hi hj f t vi vj eq
    have left := real _ h _ hi vi
    have right := real _ h _ hj vj
    obtain ⟨r,s⟩ := X.scale run (mom _ h).1 (high x h) le_rfl t
    exact X.opened ev (W := W) (left.inc right s s) left.atSite right.atSite
      left.real right.real (spelling left s (script x h i hi vi _ _)) (spelling right s (script x h j hj vj _ _)) vi vj eq
  intro x y hx hy i hi hj f t b w vi vj eq
  have left := real _ hx _ hi vi
  have right := real _ hy _ hj vj
  obtain ⟨r,s,u⟩ := common_scale w (high _ hx) (high _ hy)
  exact X.opened ev (W := W) (left.inc right s u) left.atSite right.atSite
    left.real right.real (spelling left s (script x hx i hi vi _ _)) (spelling right u (script y hy i hj vj _ _)) vi vj eq
end Input
end
end R5ZHZYScan
