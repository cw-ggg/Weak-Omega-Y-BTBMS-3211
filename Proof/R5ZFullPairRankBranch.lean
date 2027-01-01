import R5ZFullPairRankBridge
import R4PrefixArchive
import R5ZStableSeedsRun
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFullPairRank
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R4Validity (enc col cell)
open R5PointAnchor (child code blocks)
open R5TriProbe (R)
open KCheck.UnderK.Second (bare)
open Ordinal
noncomputable section

def stripe (k n j : ℕ) : BTBMS.Column :=
  List.replicate (k+1) (pair j) ++ List.replicate n (j,.empty)

def array (k n m : ℕ) : BTBMS.Forest := .node ([] :: (List.range m).map (stripe k n))

theorem stripe_raise (k n j : ℕ) :
    raiseColumn 1 j (col (stripe k n 0)) = col (stripe k n j) := by
  apply column_eq
  simp only [raised_entries,R4Validity.entries,stripe,List.map_append,List.map_replicate]
  simp [pair,raised,cell,R4Validity.enc_node,R4Validity.enc_empty,col,Expr.ofColumns,Column.ofEntries,
    raise,raiseColumn,bump,Nat.add_comm];omega

theorem tile (k n j m : ℕ) : blocks [] (col (stripe k n 0)) 1 j m =
    (List.range' j m).map (fun i => col (stripe k n i)) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [R5PointAnchor.blocks,Nat.mul_one,stripe_raise,ih,List.range'_succ];rfl

theorem rows (k n m : ℕ) : (child (child (dst k true) (n+1)) m).val.val = array k n m := by
  have a : code (child (dst k true) (n+1)) = one.snoc ((col (stripe k n 0)).snoc 1 .nil) := by
    rw [code,special,slots, R4Validity.enc_node,List.map_cons,List.map_cons,List.map_nil,
      List.replicate_succ' (n:=n),←List.append_assoc,R4Validity.col_snoc,R4Validity.enc_empty];rfl
  apply R4Validity.enc_injective
  apply R5PointAnchor.next_code
  rw [a,R5PointAnchor.cut_root (x:=one) (cs:=[]) rfl,show one.columns.length = 1 from rfl,
    tile,array,R4Validity.enc_node,List.map_cons,List.map_map,List.range_eq_range'];rfl

theorem bare_rows (k m : ℕ) : (child (dst k false) m).val.val = array k 0 m := by
  rw [←first];exact rows k 0 m

theorem between (k : ℕ) : R (R5TriProbe.child 1 k) < R (dst k false) ∧
    R (dst k false) < R (dst k true) ∧ R (dst k true) < R (R5TriProbe.child 1 (k+1)) := by
  refine ⟨?_,?_,?_⟩
  · rw [←zero,←first];exact R5PointAnchor.increasing (live k true) (by decide : 0 < 1)
  · rw [←first];exact R5PointAnchor.smaller (live k true).ne _
  apply R5PointAnchor.code_lt.mpr
  have a := R5PointAnchor.gen (R5TriProbe.child 1 (k+1))
  change Generated (enc (R5TriProbe.A 1 (k+2))) at a
  change ExprLt (enc (dst k true).val.val) (enc (R5TriProbe.A 1 (k+2)))
  rw [raw,spelled,full];rw [full] at a
  apply (R4Prefix.Archive.proper a _ _).2.1
  · exact .inside (.heads (by simp [bare]) ⟨[(2,.nil)],rfl⟩)
  · simp [top,bare]

theorem ordered (p : Bool) (k : ℕ) : R (R5TriProbe.child 1 k) < R (dst k p) ∧
    R (dst k p) < R (R5TriProbe.child 1 (k+1)) := by
  obtain ⟨a,b,c⟩ := between k
  cases p
  · exact ⟨a,b.trans c⟩
  exact ⟨a.trans b,c⟩

theorem inc (p : Bool) : StrictMono (fun k => R (dst k p)) :=
  strictMono_nat_of_lt_succ fun k => (ordered p k).2.trans (ordered p (k+1)).1

theorem limit (p : Bool) : (⨆ k, R (dst k p)) = OmegaY.PTO.b 2 := by
  rw [R5ZStableSeeds.rank 1,←R5TriProbe.limit_A]
  exact le_antisymm (Ordinal.iSup_le fun k => (ordered p k).2.le.trans (Ordinal.le_iSup _ _))
    (Ordinal.iSup_le fun k => (ordered p k).1.le.trans (Ordinal.le_iSup _ _))
end
end R5ZFullPairRank
