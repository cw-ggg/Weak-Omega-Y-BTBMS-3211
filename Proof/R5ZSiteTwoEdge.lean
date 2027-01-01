import R5ZCantorSevenHead

/-! 第三枚实头的首个实际 ε 叶。用原生数字搜索及有限网格直接核对两边。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
namespace R5ZSiteTwo
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5ZFan (doubleRoot)

def secondY : Word := [4,7]
def col11 : BTBMS.Column := [(1,.empty),(1,.empty)]
def secondB : Forest := .node [doubleRoot,col11]
def endY : Word := [1,2,4,7,7]
def endB : Forest := .node [[],doubleRoot,col11,col11]
noncomputable def bound := Y.score endY

open R5Z.Short TBMSY TBMSY.BTBMS R4Validity in
theorem edge : R5Translator.EqualRank endY endB := by
  let s : ZeroY.Expr := ⟨[1,2,4,7,7],by simp [ZeroY.Legal]⟩
  have k : R5Translator.Succeeds R5Z.Compare.reference (s.values,endB) := by
    apply routed (s:=s) (k:=8)
    · simp only [Digits.inside,show s.values.length = 5 by rfl,Digits.walkTo,R5Z.Short.top_eq]
      unfold s
      decide +kernel
    · simp only [s,endB,doubleRoot,R5ZFan.lowRoot,col11,List.cons_append,List.nil_append,
        enc_node,List.map_cons,List.map_nil,col,cell,enc_empty]
      decide +kernel
  exact k.2.2

theorem edge_fixed : Fixed Y endY := by
  obtain ⟨s,t,j,k,e⟩ := edge
  have v : R5ZFan.leaf t.val.val := by
    rw [k,R5ZFan.leaf,R5ZFan.Strong,R5Global.Level.RawClean,endB,R4Validity.enc_node]
    simp only [R4Validity.col,List.map_cons,List.map_nil]
    decide +kernel
  have idx : Y.score endY = R5TriProbe.R t := by rw [← j,y_score];exact e
  rw [Fixed,idx];exact (R5ZFan.leaf_iff t).mp v

theorem edge_blocks : weak.blocks endY = [[4,7,7]] := by
  change R5Z.LetterRun.entry [1,2,4,7,7] = _
  rw [R5Z.LetterRun.entry,R5Z.StrongRun.strong,if_pos (.inl (by simp))];rfl

theorem thirdY : R5ZZoneYRun.RealHead [4,7,7] := by
  have v := (words.valid edge_fixed).2.1
  rw [edge_blocks] at v
  exact ⟨R5ZYFirst.native_iff.mp (v _ List.mem_cons_self),[7,7],rfl,by intro x i; simp at i; omega⟩

theorem earlier : endY < [1,2,4,8] := by decide

end R5ZSiteTwo
