import R5ZHZYRouteDecode
/-! 只在实际非零源词的附接栈上恢复逐格带及引用。 -/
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
open R5WTapes (Lines cited part Rewrite root_eq)
open R5WKeys (trimmed sheet expr column rise)
open R5WRebase (paidRoot norm)
open R5WTerminal (Cited Tape)
include ev

theorem Evidence.lines (c : R5WRebase.Covered R d w) (f B : Num V) : Lines R w f B := by
  have ok (i) : (R5WTapes.coloursCheck 1).check R (d i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := ev.book.finalCheck i
    exact g
  obtain ⟨l,i,ne,t⟩ := c
  obtain ⟨n,q⟩ := ev.large (max (R.pair w (R.pair f B)) (ev.clock i))
  obtain ⟨p,r⟩ := max_le_iff.mp q
  have a := ok n _ p
  simp only [R.left_pair,R.right_pair] at a
  apply a
  refine ⟨l,ev.clock i,(R5WBlocks.lt_next R).mpr r,?_⟩
  rw [show R5WMixedRows.terminal R 1 (ev.clock i) = d i from (ev.book.finish i).2]
  exact ⟨ne,t⟩

include X in
theorem tape {f B : Num V} (nz : d i ≠ R.zero) (ls : Listed R (d i) (R5WBranches.base R w) s)
    (att : Attached R s (R5WBranches.base R w) (word R w) s) (bound : col R w < len R (word R w)) :
    Tape R s w f B := by
  have laws := ev.laws
  have sound := X.checked.sound
  have print := ev.lines ⟨bound,i,nz,s,ls,att⟩ f B
  have high : phys R w < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ bound
  have law := (((X.src.inspect i).layer ls).2 _ high (base_le R _ _)).1
  rw [show get R s (phys R w) = head R w from att.2.2 _ bound] at law
  have keep : R.zero < R5WFreeze.start R w ∨ R.right (get R (head R w) R.zero) ≠ R.zero := by
    unfold R5WFreeze.start;split
    · exact .inl ((R5WBlocks.lt_next R).mpr le_rfl)
    exact .inr (by assumption)
  let a := R5WRender.entire R s (phys R w) (R5WFreeze.start R w)
  have layout := ev.seen i s w nz ls att bound (R5WFreeze.start R w)
  have all : Cited R s w (expr R a) := cited R ((layout R.zero).2 keep)
  have cols {j} (l : j < len R a) : Cited R s w (column R (get R a j)) :=
    part R all ((laws a a a).1.1 j l)
  have edit : Rewrite R (phys R w) f B (trimmed R w) := by
    unfold trimmed;split
    · exact print.2.1
    exact print.1
  have size : len R (trimmed R w) = len R (paidRoot R w f B) := by rw [root_eq];exact edit.1
  constructor
  · intro k;rw [← size];exact (R5WKeys.trimmed_eq sound w k).1
  · intro k l
    rw [← size] at l
    have t := (R5WKeys.trimmed_eq sound w k)
    have h := t.1.mp l
    obtain ⟨j,lower,par,_⟩ := law.2.2 _ h
    have paint := edit.2 k l
    rw [t.2 l] at paint
    dsimp only
    rw [root_eq]
    refine ⟨⟨j,par,paint.1 _ lower par.2⟩,paint.2,?_⟩
    have q : R5WRender.Layout R w (R5WFreeze.start R w) k a := (layout k).1
    have r := q.2.1.mpr h
    have v := part R (cols q.1) ((laws (get R a R.zero) a a).1.2.1 _ r).2
    rw [q.2.2.1 r] at v
    exact v
  intro k h
  have q := (layout k).1.2.2.2 h.1
  have l := q.1.mpr h.2
  exact ⟨print.2.2 k ((R5WBlocks.shift_ge R _ _).trans_lt h.2.1) h,by rw [← q.2 l];exact cols l⟩
end Input
end
end R5ZHZYScan
