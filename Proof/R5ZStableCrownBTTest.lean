import R5ZStableCrownBTDomain
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
open R5Z.HistStart.Bare

/-- 两棵外根，第一棵同时有高、低孩子。低孩子只有一枚起始裸，第二件正价。 -/
theorem mixed :
    let e : BPacket := .mk [] Tree.empty
    let delta : BPacket := .mk [.mk .dual e] Tree.empty
    let lo : BTree := .mk (.odd 0 [(0,delta)] []) e
    let hi : BTree := .mk (.odd 1 [(1,e)] []) e
    let ts : List BTree := [.mk (.odd 0 [(0,e)] [hi]) (.mk [lo] Tree.empty), .mk (.odd 0 [(0,e)] []) e]
    let D := forest [[],bar 0 3,bar 1 3,[(1,Tree.empty),(0,forest [bar 3 2])],bar 0 3]
    ReadBT D ts ∧ (∀ us, ReadBT D us ↔ us = ts) ∧ (∀ J, WriteBT ts J ↔ J = D) := by
  intro e delta lo hi ts F
  let a : Column := [(1,Tree.empty),(0,forest [bar 3 2])]
  have low : Reads 3 1 [0,1] [a] [lo] := by
    refine .node (B:=[]) (S:=[]) (.one (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) rfl (.cons ⟨by decide +kernel,rfl,rfl,rfl⟩ .nil) rfl rfl .nil ?_ ?_ .nil
    · simp [R5ZStableInflate.Higher]
    simp [Lower]
  have high : Reads 2 1 [0,1] [bar 1 3,a] [hi,lo] := by
    refine .node (B:=[]) (S:=[a]) (.two (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) rfl (.cons ⟨by decide +kernel,rfl,rfl,rfl⟩ .nil) rfl rfl .nil ?_ ?_ low
    · simp [R5ZStableInflate.Higher]
    simp [Lower]
  have read : ReadBT F ts := by
    refine ⟨rfl,.node (B:=[bar 1 3,a]) (S:=[bar 0 3]) (.two (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) rfl (.cons ⟨by decide +kernel,rfl,rfl,rfl⟩ .nil) rfl rfl high ?_ ?_ ?_,?_⟩
    · intro t m tip low eq;rw [List.mem_singleton.mp m] at eq;unfold hi at eq;cases eq;decide
    · intro t m tip low eq;rw [List.mem_singleton.mp m] at eq;unfold lo at eq;cases eq;decide
    · refine .node (B:=[]) (S:=[]) (.two (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) rfl (.cons ⟨by decide +kernel,rfl,rfl,rfl⟩ .nil) rfl rfl .nil ?_ ?_ .nil
      · simp [R5ZStableInflate.Higher]
      simp [Lower]
    intro t m tip low eq
    rcases List.mem_cons.mp m with rfl|m
    · cases eq;rfl
    rw [List.mem_singleton.mp m] at eq;cases eq;rfl
  exact ⟨read,fun _ => ⟨fun h => h.2.1.unique read.2.1,by rintro rfl;exact read⟩,read_write read⟩

/-- 旧冠在高段为空时不能误删。 -/
theorem no_cut (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (g : pureTop 0 [] (forest (decodeHead d).cols.tail) = some s)
    (e : top 0 s (decodeHead d).cols.tail = []) :
    ∀ E, UndoRoot (decodeHead d) E ↔ E = decodeHead d := by
  have r : UndoRoot (decodeHead d) (decodeHead d) := by
    refine ⟨rfl,rfl,?_⟩
    rw [g];exact ⟨_,idle_undo u h f g e,rfl⟩
  exact fun _ => ⟨fun a => undo_unique a r,by rintro rfl;exact r⟩
end R5ZStableCrownBT
