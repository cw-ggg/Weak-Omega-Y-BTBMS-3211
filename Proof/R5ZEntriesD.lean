import R5ZGrid
open R5Z.Short TBMSY TBMSY.BTBMS R4Validity
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
namespace R5Z.Entries

theorem row_18 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4],.node [[],[(0,.node []),(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (0))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_19 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 1],.node [[],[(0,.node []),(0,.node [])],[]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 1],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_20 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 2],.node [[],[(0,.node []),(0,.node [])],[(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 2],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_21 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 3],.node [[],[(0,.node []),(0,.node [])],[(0,.node [])],[(2,.node []),(2,.node [])],[(2,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 3],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_22 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 4],.node [[],[(0,.node []),(0,.node [])],[(0,.node []),(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 4],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_23 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 5],.node [[],[(0,.node []),(0,.node [])],[(1,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 5],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_24 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 6],.node [[],[(0,.node []),(0,.node [])],[(1,.node []),(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 6],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_25 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 7],.node [[],[(0,.node []),(0,.node [])],[(1,.node []),(1,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 7],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

theorem row_26 : R5Translator.Succeeds R5Z.Compare.reference ([1, 2, 4, 8],.node [[],[(0,.node []),(0,.node []),(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 2, 4, 8],by simp [ZeroY.Legal]⟩
  apply routed (s:=s) (k:=8)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell]
    decide +kernel

end R5Z.Entries
