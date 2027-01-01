import R5ZGrid
open R5Z.Short TBMSY TBMSY.BTBMS R4Validity
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
namespace R5Z.Entries

theorem row_13 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3],.node [[],[(0,.node [])],[(1,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 3],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (0))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_14 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 1],.node [[],[(0,.node [])],[(1,.node [])],[]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 3, 1],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_15 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 2],.node [[],[(0,.node [])],[(1,.node [])],[(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 3, 2],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_16 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 3],.node [[],[(0,.node [])],[(1,.node [])],[(1,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 3, 3],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_17 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 3, 4],.node [[],[(0,.node [])],[(1,.node [])],[(2,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 3, 4],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

end R5Z.Entries
