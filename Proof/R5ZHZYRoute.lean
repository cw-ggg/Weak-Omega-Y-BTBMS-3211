import R5ZHZYRouteExit
/-! 直接以实物路线和出口构造扫描。保留核心运行与旧方块条件。 -/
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
variable (X : Input H R d u m b)

/-- 此后实切只剩旧方块上优先次序及有成员的同名下降边。 -/
structure Squares (W : X.E → Row H) : Prop where
  priority : Square V (fun x y => X.cost.rank x ≤ X.cost.rank y)
  later : ∀ e, X.startCut < e → ∀ a, (∃ x, (X.T W e).member x ∧ (X.T W e).name x = a) → Square V (R5ZHZYScan.Edge (X.T W e) a)
end Input
end
end R5ZHZYScan

namespace R5ZHZYRoute
open R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
section
variable {M : Bare.Ground V} {n : ℕ} (levels : Bare.Global M.toHeadData n) (high : 1 < n)
omit [LinearOrder (Num V)] [Zero (Num V)] in
include levels high in
theorem build (key : Old V → I) (r : Ranking M.toHeadData) :
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] {R : RawModel (Tests V)} {d u} (X : Input M.toHeadData R d u m b) {t},
    R5WHistory.Book R M.toHeadData decoder tests d t → (∀ x, ∃ i, x ≤ d i) → Compares M.toHeadData R decoder d key →
    R5WCrossSize.Priced R M.toHeadData r → (∀ i, R5WKeys.Profile R (d i)) →
    ∀ {W}, X.Done W → X.Squares W →
    letI := numBot (H := M.toHeadData) X.h
    let Z := R5WBlocks.pool R d M.toHeadData key r
    (∀ i, Z.selected X.D (u i)) →
    ∃ P : Scan M.toHeadData R.toRaw X.h X.D Z X.E X.K (O M.toHeadData), Posts R u (P.T P.first) ∧
      ∀ x y, Ticket R M.toHeadData u (numeral M.toHeadData x) → Ticket R M.toHeadData u (numeral M.toHeadData y) →
        R5WMixed.Before R decoder (loc R x) (loc R y) →
        (P.T P.first).key (numeral M.toHeadData x) < (P.T P.first).key (numeral M.toHeadData y) := by
  letI := numOrder M.toHeadData
  intro z R d u X t book large cmp price profile W v q
  let ev : Input.Evidence R M.toHeadData d := ⟨t,book,large⟩
  letI := numBot (H := M.toHeadData) X.h
  intro Z selected
  have table := v.visible.table (P := X.plan) X.data
  have edges (e : X.E) (a : Label M.toHeadData) (live : ∃ x, (X.T W e).member x ∧ (X.T W e).name x = a) :
      Square V (R5ZHZYScan.Edge (X.T W e) a) := by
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
    obtain ⟨route⟩ := X.actualRoute v ev (X.columns v profile) adj ((Plan.picked v.run _ _).mpr p) eq drop
    obtain ⟨y,t,pay⟩ := X.find v route (Input.full_check book route.j)
      (Plan.retained v.run k (top _ _)) drop l h s
    exact ⟨y,(Plan.picked v.run _ _).mp t,pay⟩
  · exact fun a k g w => closed (fun _ => ↑a) g w fun e _ =>
      .inr ⟨_,Plan.retained v.run k (top _ e),rfl⟩
  exact fun a g k i => X.body v cmp (laws X.src book large) tr k i (X.exitAt v ev cmp price k i) selected
end
end
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}
open R5WBranches R5WPool R5ZHZYCover
variable {n m b : ℕ} {F : Screen}
def Prepare (F : Screen) (n m b : ℕ) : Prop := ∀ {X : Type} {W : ℕ → X → X → Prop} (M : Bare.Ground W),
  let H := M.toHeadData
  Bare.Global H n → BareRun.Named H →
  letI := numOrder H
  ∀ [Zero (Num W)] (R : RawModel (Tests W)) (h : KeyDecode.Numbers R.toRaw),
  NatPlus.Mixed H R.toRaw → ∀ d t, R5WHistory.Book R H decoder tests d t →
  Admissible H (OldInduction.old H ∘ d) → (∀ x, ∃ i, x ≤ d i) → (∀ i, F.pass (Tests W) (d i)) →
  R5WKeys.Checked R decoder → R5WPrices.Sound R decoder → (∀ i, R5WKeys.Profile R (d i)) →
  Source R decoder d → R5WMixed.RowLaws R decoder d →
  ∀ {L : Type} [LinearOrder L] (key : Old W → L) (p : Ranking H),
  Compares H R decoder d key → R5WCrossSize.Priced R H p →
  ∀ u, Admissible H u → (∀ i, R5WBlocks.member H R d (u i)) →
  letI := numBot (H := H) h
  ∀ D : Tails (Num W) (Old W), D.admissible = Admissible H → D.shift = (PA.numbers R.toRaw).plus →
  let Z := R5WBlocks.pool R d H key p
  (∀ i, Z.selected D (u i)) →
  ∃ B : Input H R d u m b, B.D = D ∧ (R5WLogic.Low W B.step → ∃ g, B.CoreGraph g ∧ (B.decode g (Times.middle B.code)).take = B.mid) ∧ ∀ w, B.Done w → B.Squares w

theorem supply (levels : 1 < n) (prepare : Prepare F n m b) : F.Supply n := by
  intro X W M H g names
  letI := numOrder H
  intro z R h mix d t book old large pass checked sound profile src laws L o key p cmp cost u ad mem
  letI := numBot (H := H) h
  intro D adm shift Z selected
  obtain ⟨B,e,core,q⟩ := prepare M g names R h mix d t book old large pass checked sound profile
    src laws key p cmp cost u ad mem D adm shift selected
  obtain ⟨graph,run,mid⟩ := core B.step_low
  obtain ⟨w,done,_⟩ := B.completeRun (B.fromGraph run mid)
  subst D
  obtain ⟨P,post,pair⟩ := build g levels key p B book large cmp cost profile done (q w done) selected
  exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,P,post,pair⟩
end
end R5ZHZYRoute
