import R5ZHZYScan
/-! 在共尾验史簿中查找一对真实位置。栈同时满足本层附接及沿走法的旧层一致性。 -/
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
structure Evidence (R : RawModel (Tests V)) (H : HeadData V) (d : Num V → Num V) where
  clock : Num V → Num V
  book : R5WHistory.Book R H decoder tests d clock
  large : ∀ x, ∃ i, x ≤ d i
variable (E : Evidence R H d)
include E in
theorem Evidence.test (i) : R5WReselectSend.Check R decoder (d i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := R5WTapes.project (E.book.finalCheck i)
  exact (R5WReselectSend.congruent (R5WReselectReview.extended extra).2.2.2 _).mp h.1

include E in
theorem Evidence.laws : R5WRender.Laws R decoder := by
  intro x y t
  obtain ⟨n,l⟩ := E.large (R.pair x (R.pair y t))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,_⟩ := E.book.finalCheck n
  have q := a _ l
  simp only [R.left_pair,R.right_pair] at q
  exact q

include E in
theorem Evidence.shifts : R5WRender.Shifts R := by
  intro i t a l
  obtain ⟨n,w⟩ := E.large (R.pair i (R.pair t a))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,test,_⟩ := E.book.finalCheck n
  have q := test _ w
  simp only [R.left_pair,R.right_pair] at q
  exact q l

include E in
theorem Evidence.boundary (i) : R5WChanges.Boundary R (d i) :=
  (E.book.finalCheck i).2.2.2.2.2.2.2.2.2.2.1

include E in
theorem Evidence.seen (i s z) (nz : d i ≠ R.zero) (t : Listed R (d i) (R5WBranches.base R z) s)
    (u : Attached R s (R5WBranches.base R z) (word R z) s) (l : col R z < len R (word R z)) (k j) :
    let a := entire R s (phys R z) k
    R5WRender.Layout R z k j a ∧ ((R.zero < k ∨ R.right (get R (head R z) R.zero) ≠ R.zero) →
      R5WRender.Covered R s (phys R z) a) := by
  obtain ⟨n,w⟩ := E.large (R.pair (E.clock i) (R.pair s (R.pair z (R.pair k j))))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := E.book.finalCheck n
  have q := ok _ w
  simp only [R.left_pair,R.right_pair] at q
  apply q
  have e : R5WMixedRows.terminal R 1 (E.clock i) = d i := (E.book.finish i).2
  rw [R5WRender.Witness,e];exact ⟨nz,t,u,l⟩

open R5WCrossOpen (line gate numAt)
open R5WPool (level)
open R5WBlocks (Walk node)

structure Site (_X : Input H R d u m b) (z s v : Num V) : Prop where
  pos : d i ≠ R.zero
  valid : R5WCrossStep.Valid R z
  src : R.left z = d i
  walk : Walk R (R.left z) v (depth R z)
  agree : ∀ j < depth R z, R5WCrossStep.tick R z j = node R v j
  wordEq : word R z = line R v (depth R z)
  baseEq : R5WBranches.base R z = level R v (depth R z)
  listed : Listed R (d i) (R5WBranches.base R z) s
  attached : Attached R s (R5WBranches.base R z) (word R z) s
  fl : R5WCrossStep.Follows R s v (depth R z)

variable {X} (a : Site X (i := i) z s v)
include a

theorem Site.lines (u : Num V) (l : u = z ∨ Below R u z) : get R s (phys R u) = head R u := by
  rcases l with rfl|l
  · exact a.attached.2.2 _ a.valid.2.1
  exact R5WCrossOpen.rows R a.walk a.agree a.attached a.fl l

theorem Site.bound : phys R z < len R s := by
  rw [a.attached.1];exact R5WBlocks.shift_strict R _ a.valid.2.1

theorem Site.bill (a₀ : Evidence R H d) (b : Site X (i := j) w t r₀)
    (down : Below R w z) (l : k < len R (get R s (phys R z))) (p q : Num V) :
    Bill R decoder s t (phys R z) (phys R w) k p q := by
  let o := R.pair (R.pair (R.pair s t) (R.pair v (depth R z)))
    (R.pair (R.pair (depth R w) (col R z)) (R.pair (R.pair (col R w) k) (R.pair p q)))
  obtain ⟨n,u⟩ := a₀.large (max o (a₀.clock i))
  have h := a₀.test n (a₀.clock i) ((R5WBlocks.lt_next R).mpr (max_le_iff.mp u).2)
  rw [show R5WMixedRows.terminal R _ _ = d i from (a₀.book.finish i).2] at h
  have m := h a.pos o ((R5WBlocks.lt_next R).mpr (max_le_iff.mp u).1)
  simp only [R5WReselectSend.Scan,o,R.left_pair,R.right_pair] at m
  have loc : (depth R w = depth R z ∧ col R w < col R z ∨
      depth R w < depth R z ∧ col R w ≤ gate R v (depth R w)) ∧
      word R w = line R v (depth R w) ∧ R5WBranches.base R w = level R v (depth R w) := by
    rcases down.2.2.2 with ⟨flat,lt,_⟩|deep
    · rw [flat.1];exact ⟨.inl ⟨rfl,lt⟩,flat.2.2.1.trans a.wordEq,flat.2.2.2.trans a.baseEq⟩
    obtain ⟨lo,u,l⟩ := R5WCrossOpen.prior_site R a.walk a.agree down deep
    exact ⟨.inr ⟨deep.1,lo⟩,u,l⟩
  have q := m (a.src ▸ a.walk) a.fl
  unfold numAt at q
  rw [← a.wordEq,← a.baseEq,← loc.2.1,← loc.2.2] at q
  have seen : Listed R (d i) (R5WBranches.base R w) t := by
    rw [← a.src,← down.2.2.1,b.src];exact b.listed
  exact q a.listed a.attached seen b.attached loc.1 a.valid.2.1 l
omit a

variable (X)
theorem siteOf {i : Num V} (val : R5WCrossStep.Valid R z) (src : R.left z = d i)
    (nz : d i ≠ R.zero) : ∃ s v, Site X (i := i) z s v := by
  obtain ⟨v,walk,agree,eq,base⟩ := R5WCrossStep.Valid.walk R val
  obtain ⟨s,ls,att,fl⟩ := R5WCrossStep.stack R (src.symm ▸ X.src.inspect i) walk
  rw [← eq,← base] at att
  rw [src,← base] at ls
  exact ⟨_,_,nz,val,src,walk,agree,eq,base,ls,att,fl⟩

include run in
theorem sourceAt (pick : (W X.startCut).take x) (load : Load R H x z f) :
    ∃ i, R.left z = d i ∧ d i ≠ R.zero := by
  obtain ⟨i,p,e,h⟩ := X.anchor run pick load
  obtain ⟨⟨a,t,_⟩,root⟩ := R5WTerminal.rooted X.src X.mem e
  have small : R.zero < d a := ((R5WBlocks.zero_le R _).trans_lt root.closed.1).trans_le
    (((X.src.marked a).2.1.1 _ (root.bound.trans_eq t)).1.trans (root.bound.trans_eq t))
  exact ⟨a,h.2.2.1.symm.trans t,small.ne'⟩

include run in
theorem frameAt (pick : (W X.startCut).take x) (load : Load R H x z f) :
    ∃ i s v, Site X (i := i) z s v := by
  obtain ⟨i,src,nz⟩ := X.sourceAt run pick load
  exact ⟨i,X.siteOf (X.layer_of run pick load).1 src nz⟩
end Input
end
end R5ZHZYScan
