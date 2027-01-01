import R5ZStableProtectBTHead
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 单宿主正价和两裸子列的局部试件。 -/
def Sample (b c : Column) : Prop := b = [(0,forest [[(1,Tree.empty)]])] ∧
  c = [(1,Tree.empty),(1,Tree.empty)]

theorem example_flag (v : Sample b c) : Flag [[]] b false ∧ top 1 one [c] = [c] := by
  obtain ⟨rfl,rfl⟩ := v
  refine ⟨⟨.next (q:=0) (by decide) ?_ .stop,?_⟩,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem optional_change (v : Sample b c) :
    let T := lowColumn 1 b :: (shift 1 1 (forest [c])).cols
    T ≠ [c] ∧ Wrap 1 b false [c] T ∧ Unwrap 1 b false T [c] := by
  have k := (example_flag v).2
  refine ⟨?_,?_,?_⟩
  · intro e;have z := congrArg List.length e;rw [PhysBT.shift_cols,List.length_cons,List.length_map] at z;exact (by decide : 2 ≠ 1) z
  · unfold Wrap;rw [k];dsimp only
    rw [if_neg (by simp)]
    refine ⟨Tree.empty,rfl,?_⟩
    rw [if_neg (by rintro ⟨_,_,h,_⟩;contradiction)]
    rfl
  obtain ⟨rfl,rfl⟩ := v
  unfold Unwrap
  rw [List.head?_cons,if_pos rfl,List.tail_cons];dsimp only
  rw [if_neg (by decide +kernel)]
  refine ⟨[[(1,Tree.empty),(1,Tree.empty)]],Tree.empty,?_,?_,?_⟩
  · decide +kernel
  · rw [if_pos (by decide +kernel)];rfl
  rfl
end R5ZStableProtectBT
