import R5ZStableManyBTThree
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 逐步存在性无需预给任何成功日志。每个位置只在实际公用根核对未撤档。 -/
theorem prefixes (h : RowsOK A (forest R))
    (test : ∀ B c T, ScanTo A R B (c::T) → Public (B ++ [c]) B.length → MenuTest B c (PhysBT.body B.length T))
    (n : ℕ) : ∃ B T, ScanTo A R B T ∧ RowsOK B (forest T) ∧ (T = [] ∨ B.length = A.length+n) := by
  induction n with
  | zero => exact ⟨A,R,.start,h,.inr rfl⟩
  | succ n ih =>
    obtain ⟨B,T,u,y,k⟩ := ih
    cases T with
    | nil => exact ⟨_,_,u,y,.inl rfl⟩
    | cons c T =>
      have len : (B ++ [c]).length = A.length+(n+1) := by
        rw [List.length_append,List.length_singleton,k.resolve_left (by simp),Nat.add_assoc]
      by_cases pub : Public (B ++ [c]) B.length
      · obtain ⟨_,⟨_,_,_,_,⟨j,next⟩,_⟩,_⟩ := scan_next h u pub (test _ _ _ u pub)
        exact ⟨_,_,next,j.2.1,.inr len⟩
      exact ⟨_,_,.pass u pub,y.tail,.inr len⟩

open R5ZStableBT (encodeHead decodeHead decode_encode stable)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)

/-- 由 U 恢复出的 J 在空根无纯口。头取计算结果的实编码，免查最高档输出相等。 -/
theorem computed (table : RealTable D) :
    ∃! L, execute [] [] D = some L ∧ Finished [] [] D L ∧ Versions [] [] D L ∧
      let J := finalBody 0 D L
      let U := forest ([]::D.cols)
      let d := encodeHead (forest ([]::J.cols))
      RealHead d → stable d = true → FiniteLeaves d → pureTop 0 [] J = none →
      Quiet [[]] J.cols → LowRows 0 U.cols → (∀ t ∈ L, Faces [] [] t) → Listed [] [] D L (menu 0 J) →
      (∀ V, Forward (decodeHead d) V ↔ V = U) ∧ (∀ E, Back U E ↔ E = decodeHead d) ∧
      ∀ e, (∃ E, Back U E ∧ encodeHead E = e) ↔ e = d := by
  obtain ⟨L,⟨e,f,k,_,ok⟩,_⟩ := three table
  refine ⟨L,⟨e,f,k,?_⟩,fun _ v => Option.some.inj (v.1.symm.trans e)⟩
  dsimp only
  intro u h finite pure
  refine ok _ u h finite ?_
  rw [decode_encode (y:=forest ([]::(finalBody 0 D L).cols)) rfl]
  refine ⟨rfl,rfl,?_⟩
  rw [show (forest ([]::(finalBody 0 D L).cols)).cols.tail = (finalBody 0 D L).cols from rfl,
    unpack,pure]
end R5ZStableManyBT
