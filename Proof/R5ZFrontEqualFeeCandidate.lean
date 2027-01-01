import R5ZFrontEqualFeeOrder
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
namespace R5ZFrontEqualFee
open BTBMS R5Z.PhysBT
open R5ZStableInflate (BTree)
open R5ZSelfPacketBT (ReadBT readBT writeBT readBT_spec)
open R5ZSelfPassBT (inflateHead deflateHead)
open R5ZTipOrder (Same ordinary forestLT)
variable {X Y J K : Forest} {r s : List BTree} {fuel : ℕ}

/-- 当本头也有成功的读图时，写侧像条件正是对所有成功读头均能反映严格序和相等的条件。 -/
theorem exact_image (wr : (writeBT fuel r).bind deflateHead = some X)
    (self : (inflateHead X).bind readBT = some s) :
    (∃ L, ReadBT L r) ↔ ∀ Y t, (inflateHead Y).bind readBT = some t →
      Same (· < ·) (forestLT ordinary) X Y r t := by
  refine ⟨fun img _ _ rd => candidate_read img wr rd,?_⟩
  intro h
  obtain rfl := (h X s self).2.mp rfl
  obtain ⟨J,_,d⟩ := Option.bind_eq_some_iff.mp self
  exact ⟨J,readBT_spec.mp d⟩

namespace Boundary
open R5ZSelfPassBT (H T)
open R5ZFrontOrdinaryOrder.Family (delta low nilFee trees)

abbrev lost : List BTree := [.mk (.odd 0 [(0,nilFee),(0,delta 0)] [low 0 0]) nilFee]

theorem write : writeBT 4 lost = some T := by rfl

theorem lost_lt : forestLT ordinary lost (trees 0 0) := by
  apply List.Lex.rel
  rw [R5ZTipOrder.tree_eq]
  left
  rw [R5ZTipOrder.tip_eq]
  refine .inr ⟨rfl,?_⟩
  rw [R5ZTipOrder.tie]
  left
  apply List.Lex.rel
  refine .inr ⟨rfl,?_⟩
  rw [R5ZTipOrder.packet_eq]
  exact .inl List.Lex.nil

theorem collision : R5ZZoneBTRun.RealHead H ∧ R5ZStableProtectBT.Result H T ∧
    (writeBT 4 lost).bind deflateHead = some H ∧
    (inflateHead H).bind readBT = some (trees 0 0) ∧
    ¬(∃ L, ReadBT L lost) ∧ ¬Same (· < ·) (forestLT ordinary) H H lost (trees 0 0) := by
  have wr : (writeBT 4 lost).bind deflateHead = some H := by
    rw [write,Option.bind_some,R5ZSelfPassBT.deflate_head]
  have rd : (inflateHead H).bind readBT = some (trees 0 0) := by
    rw [R5ZSelfPassBT.inflate_head,Option.bind_some];exact R5ZSelfPacketBT.read_table
  have bad : lost ≠ trees 0 0 := by simp [lost,trees]
  exact ⟨R5ZSelfPassBT.real,R5ZSelfPassBT.physical,wr,rd,
    fun img => bad ((candidate_read img wr rd).2.mp rfl),fun g => bad (g.2.mp rfl)⟩
end Boundary
end R5ZFrontEqualFee
