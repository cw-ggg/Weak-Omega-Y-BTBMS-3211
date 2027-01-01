import R5ZCantorSiteNative
/-! The least omitted weak head is 4,7. Its literal rank partner is row 25. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.Seven
open Site (ySite)
open Weak (Word)
open R5ZZoneYRun (treeHead)
open BTBMS (Forest)
open R5Translator (EqualRank)
open Ordinal hiding zero
open scoped Ordinal

def endY : Word := [1,2,4,7]
def endB : Forest := .node [[],[(0,.empty),(0,.empty)],[(1,.empty),(1,.empty)]]
noncomputable def bound := Y.score endY

theorem edge : EqualRank endY endB := R5Z.Confirmed.row_25.2.2

theorem edge_fixed : Fixed Y endY := by
  obtain ⟨s,t,j,k,e⟩ := edge
  have v : R5ZFan.leaf t.val.val := by
    rw [k,R5ZFan.leaf,R5ZFan.Strong,R5Global.Level.RawClean,endB,R4Validity.enc_node]
    simp only [R4Validity.col,R4Validity.cell,List.map_cons,List.map_nil,R4Validity.enc_empty]
    decide +kernel
  have idx : Y.score endY = R5TriProbe.R t := by rw [← j,y_score];exact e
  rw [Fixed,idx];exact (R5ZFan.leaf_iff t).mp v

theorem edge_blocks : weak.blocks endY = [[4,7]] := by
  change LetterRun.entry [1,2,4,7] = _
  rw [LetterRun.entry,StrongRun.strong,if_pos (.inl (by simp))];rfl

theorem first_head : R5ZYFirst.Native [4,7] := by
  have p := (words.valid edge_fixed).2.1
  rw [edge_blocks] at p
  exact p _ List.mem_cons_self
end R5Z.Cantor.Queries.Seven
