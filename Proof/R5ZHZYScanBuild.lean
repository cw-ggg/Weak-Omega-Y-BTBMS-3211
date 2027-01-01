import R5ZHZYScanWire
import R5ZHZYScanSquare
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
open R5WRebase (Laws)

theorem laws (src : R5WBranches.Source R decoder d) {t : Num V → Num V}
    (book : R5WHistory.Book R H decoder tests d t) (large : ∀ x, ∃ i, x ≤ d i) :
    Laws R decoder d := by
  obtain ⟨_,_,p⟩ := R5WMixed.source R src.marked (R5WTapes.terminal book)
  have ok := fun i => (p i).2.1.1
  constructor
  · intro x f B a c
    obtain ⟨l,q⟩ := R5WRebase.available R book a c
    obtain ⟨n,r⟩ := large l
    obtain ⟨u,v,w⟩ := q _ r
    simpa only [R.left_pair,R.right_pair] using (ok n _ u _ v w).1
  intro x f y g B a b c e
  obtain ⟨l,q⟩ := R5WRebase.available R book a c
  obtain ⟨k,s⟩ := R5WRebase.available R book b e
  obtain ⟨n,r⟩ := large (max l k)
  obtain ⟨u,v,w⟩ := q _ (max_le_iff.mp r).1
  obtain ⟨_,j,h⟩ := s _ (max_le_iff.mp r).2
  simpa only [R.left_pair,R.right_pair] using (ok n _ u _ v w).2 _ j h

namespace Input
variable (X : Input H R d u m b)

structure Local (key : Old V → I) (r : Ranking H) (W : X.E → Row H) : Prop where
  priority : Square V (fun x y => X.cost.rank x ≤ X.cost.rank y)
  later : ∀ e, X.startCut < e → ∀ a, (∃ x, (X.T W e).member x ∧ (X.T W e).name x = a) → Square V (Edge (X.T W e) a)
  links : X.Links W
  exit : ∀ a q, (W X.terminal).keep a → Issued H a q → X.Exit key r W a q

/-- 只在非有限尾上求解，合格与取用两张表按同一个判词延拓至有限尾。 -/
structure Prefix (W : X.E → Row H) : Prop where
  run : ∀ e, before X.code 0 e → W e = X.plan.next W e
  visible : Plan.Visible X.layout.events W
  mid : (W (middle X.code)).take = X.mid

open R5WLogic

abbrev step := X.plan.wire X.layout.events

theorem step_low : Low V X.step := Plan.low X.data X.names X.adm

/-- `g` 只须记录有限尾以前的切。右端按本切戳截断。 -/
def CoreGraph (g : U) := ∀ e, before X.code 0 e →
  let i := X.layout.events.code e
  ∀ y, view V g i y ↔ X.step (prior V (view V g) i) i y

abbrev decode (g : U) := Plan.unpack H X.layout.events (view V g)

theorem fromGraph {g : U} (r : X.CoreGraph g) (mid : (X.decode g (middle X.code)).take = X.mid) :
    X.Prefix (X.decode g) :=
  ⟨fun e l => Plan.decode X.layout.stamp _ e (r e l),Plan.unpack_view g,mid⟩

theorem completeRun {W : X.E → Row H} (p : X.Prefix W) :
    ∃ v, X.Done v ∧ ∀ e, before X.code 0 e → v e = W e := by
  have acc (n : ℕ) : ∃ v, (∀ e, before X.code n e → v e = X.plan.next v e) ∧
      Plan.Visible X.layout.events v ∧ ∀ e, before X.code 0 e → v e = W e := by
    induction n with
    | zero => exact ⟨W,p.run,p.visible,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨v,r,a,h⟩ := ih
      refine ⟨X.plan.next v,?_,Plan.next_visible X.data X.names X.adm a,?_⟩
      · exact fun e s => X.plan.causal v e fun t lt => r t (earlier X.code lt s)
      intro e s
      have z : before X.code n e := by unfold before at *;split at * <;> trivial
      exact (r e z).symm.trans (h e s)
  obtain ⟨v,r,a,h⟩ := acc (2*(b+1)+1)
  refine ⟨v,⟨?_,a,by rw [h (middle X.code) (by trivial),p.mid]⟩,h⟩
  exact fun e => r e (by unfold before;split;trivial;exact Fin.isLt _)
end Input

section
variable {M : Bare.Ground V} {n : ℕ} (levels : Bare.Global M.toHeadData n) (high : 1 < n)
local notation "H₀" => M.toHeadData
omit [LinearOrder (Num V)] [Zero (Num V)] in
include levels high in
theorem build (key : Old V → I) (r : Ranking H₀) :
    letI := numOrder H₀
    ∀ [Zero (Num V)] {R : RawModel (Tests V)} {d u} (X : Input H₀ R d u m b) {t},
    R5WHistory.Book R H₀ decoder tests d t → (∀ x, ∃ i, x ≤ d i) → Compares H₀ R decoder d key →
    (∀ i, R5WKeys.Profile R (d i)) →
    ∀ {W}, X.Done W → X.Local key r W →
    letI := numBot (H := H₀) X.h
    let Z := R5WBlocks.pool R d H₀ key r
    (∀ i, Z.selected X.D (u i)) →
    ∃ P : Scan H₀ R.toRaw X.h X.D Z X.E X.K (O H₀), Posts R u (P.T P.first) ∧
      ∀ x y, Ticket R H₀ u (numeral H₀ x) → Ticket R H₀ u (numeral H₀ y) →
        R5WMixed.Before R decoder (loc R x) (loc R y) →
        (P.T P.first).key (numeral H₀ x) < (P.T P.first).key (numeral H₀ y) := by
  letI := numOrder H₀
  intro z R d u X t book large cmp profile W v q
  letI := numBot (H := H₀) X.h
  intro Z selected
  have table := v.visible.table (P := X.plan) X.data
  have edges (e : X.E) (a : Label H₀) (live : ∃ x, (X.T W e).member x ∧ (X.T W e).name x = a) :
      Square V (Edge (X.T W e) a) := by
    rcases (show X.startCut ≤ e from bottom _ e).eq_or_lt with eq|lt
    · subst e; exact X.firstEdge W a live
    exact q.later e lt a live
  have tr := trace M levels high X.names X.h table X.cost q.priority edges
  have closed := fusion (M := M) X.names table X.adm levels high v.run X.layout.stamp (X.cuts W) edges
  refine ⟨⟨X.layout.events,X.layout.stamp,X.startCut,X.terminal,bottom _,top _,X.T W,table,
    X.cost,slots R X.names,(fun a e => (W e).keep a),v.visible.small,tr,X.cuts W,
    (fun _ x _ => R5WFreeze.support R x _),X.sizes,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    X.posts W,fun x y a c => (X.pair W x y a c).mpr⟩
  · intro e ne x
    exact (Plan.inter _ ne _).trans (forall_congr' fun g => forall_congr' fun _ => Plan.picked v.run g x)
  · intro e a pos prev g f issued rep hit
    apply (Plan.request v.run _ _).mpr
    refine ⟨pos,prev,g,issued,rep.1,?_⟩
    rintro x ⟨i,m⟩
    obtain rfl := (rep.2 i x).mp m
    exact ⟨(Plan.picked v.run _ _).mpr (hit i).1,(hit i).2⟩
  · exact fun _ a => X.spent v ((Plan.picked v.run _ _).mpr a)
  · exact fun f g l w => closed f g w (fun e ⟨y,c⟩ => .inl (l e ⟨_,y,c⟩))
  · exact fun i e adj a _ => X.change v (X.columns v profile) i e adj a
  · exact fun a _ i e adj => X.change v (X.columns v profile) i e adj ↑a
  · rintro a k i e adj x p eq ⟨l,h,s⟩ drop
    obtain ⟨route⟩ := X.route v (X.columns v profile) q.links adj ((Plan.picked v.run _ _).mpr p) eq drop
    obtain ⟨y,t,pay⟩ := X.find v route (Input.full_check book route.j)
      (Plan.retained v.run k (top _ _)) drop l h s
    exact ⟨y,(Plan.picked v.run _ _).mp t,pay⟩
  · exact fun a k g w => closed (fun _ => ↑a) g w fun e _ =>
      .inr ⟨_,Plan.retained v.run k (top _ e),rfl⟩
  exact fun a g k i => X.body v cmp (laws X.src book large) tr k i (q.exit a g k i) selected
end
end
end R5ZHZYScan
