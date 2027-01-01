import R5ZHZYScanStamp
import R5ZHZYScanBuild
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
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
  ∃ B : Input H R d u m b, B.D = D ∧ (R5WLogic.Low W B.step → ∃ g, B.CoreGraph g ∧ (B.decode g (Times.middle B.code)).take = B.mid) ∧ ∀ w, B.Done w → B.Local key p w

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
  obtain ⟨P,post,pair⟩ := build g levels key p B book large cmp profile done (q w done) selected
  exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,P,post,pair⟩
end
end R5ZHZYScan
