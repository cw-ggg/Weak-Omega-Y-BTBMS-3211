import R5ZStableProtectBTStatic
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}
open R5ZStableInflate (RootTop first_apply root_body root_stack root_get)
open R5ZStableBT (original_run stable_iff)

/-- 已知最高档无动作时，从实头先算低接输出，无需预给中间表或复原表。 -/
theorem from_head (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (pure : pureTop 0 [] (forest (decodeHead d).cols.tail) = none)
    (rest : TopRest [[]] (decodeHead d).cols.tail)
    (ends : Ends (decodeHead d)) (free : Unchanged (decodeHead d)) (slots : Attachments (decodeHead d))
    (low : CanLow 0 [[]] (decodeHead d).cols.tail) : ∃! V, Result d V := by
  let D := forest (decodeHead d).cols.tail
  have first : RootTop (decodeHead d) (forest ([]::D.cols)) := by
    refine ⟨rfl,rfl,?_⟩;rw [pure];rfl
  have std := decode_std u h f
  have input := same_gate std ends free (root_stack d) (root_get d) .stop
  rw [root_body u h] at input
  have legal : Legal [([] : Column)].length D := legal u h f first
  have flat := flat_layer (A:=[[]]) std ends free slots legal (by
    intro P c T e;apply atSite (root_stack d) (root_get d);rw [root_body u h];exact e)
  obtain ⟨T,⟨post,pre⟩,_⟩ := low_round (root_low low) le_rfl
  have a : Inflate (decodeHead d) (forest T) := ⟨D,D,D,first,rest,flat.2,input.2,post⟩
  have b : Deflate (forest T) (decodeHead d) := ⟨D,D,[],(pre _).mpr rfl,input.1,flat.1,rest,(root_back u h f first).1⟩
  have eq := (original_run u.1 (stable_iff.mp h).2.2.2).2.2.1
  refine ⟨_,⟨fun _ => ⟨fun v => inflate_unique u h f v a,by rintro rfl;exact a⟩,
    fun _ => ⟨fun v => deflate_unique v b,by rintro rfl;exact b⟩,fun _ => ⟨?_,?_⟩⟩,
    fun _ v => ((v.1 _).mp a).symm⟩
  · rintro ⟨E,t,rfl⟩;rw [deflate_unique t b,eq]
  rintro rfl;exact ⟨_,b,eq⟩
end R5ZStableProtectBT
