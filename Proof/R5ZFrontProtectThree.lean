import R5ZFrontProtectVisits
import R5ZFrontBTWindowSource
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}
open R5ZStableBT (decodeHead)
open R5ZStableInflate (RootTop)
open R5ZFrontBTGate (Window Deferred Provisional)
open R5ZFrontBTWindow (sourceTest gate)
open R5ZZoneBTRun (RealHead)

theorem three (seed : Seed [] [] D) (test : LocalTests [] [] D) (low : CanLow 0 [[]] D.cols) :
    ∃! L, execute [] [] D = some L ∧ Finished [] [] D L ∧ Versions [] [] D L ∧
      let J := finalBody 0 D L
      RowsOK [[]] J ∧ (AtVisits [[]] J.cols → (∃ f, Spent [[]] J.cols f) →
        ∃! K : Forest, Pre ReadGuard [[]] J.cols K.cols ∧ Post PutGuard [[]] K.cols J.cols ∧
          ∃! V : Forest, LowPost [] ([]::D.cols) V.cols ∧ LowPre [] V.cols ([]::D.cols) ∧
          ∀ H, Provisional H → RootTop (decodeHead H) (forest ([]::K.cols)) →
          (Window H ↔ gate H ≠ none ∨ sourceTest D L = true) ∧
          (gate H ≠ none ∨ sourceTest D L = true → Deferred H → RealHead H) ∧
          (Highest [[]] J.cols → Result H V)) := by
  obtain ⟨L,⟨run,fin,ver,rows,more⟩,_⟩ := R5ZFrontBTWindow.three seed
    (checks seed.start seed.en seed.rank seed.store test) low
  refine ⟨_,⟨run,fin,ver,rows,?_⟩,fun _ y => Option.some.inj (y.1.symm.trans run)⟩
  rintro act ⟨f,spent⟩
  have first : RowsOK [[]] (forest (finalBody 0 D L).cols) := by rw [HistRun.unpack];exact rows
  obtain ⟨K,⟨pre,post,V,⟨fw,bw,res⟩,_⟩,_⟩ := more ⟨visits first act,spent_finite spent⟩
  refine ⟨K,⟨pre,post,V,⟨fw,bw,?_⟩,fun _ u => cols_inj (low_post_unique u.1 fw)⟩,
    fun _ a => cols_inj (pre_unique (r:=ReadGuard) read_single a.1 pre)⟩
  intro H p top
  have iff0 := R5ZFrontBTWindow.source_iff p fin.trace pre top
  exact ⟨iff0,fun y => R5ZFrontBTWindow.real p (iff0.mpr y),fun a => (res _ p top).2.2 (highest a .start pre)⟩
end R5ZFrontProtect
