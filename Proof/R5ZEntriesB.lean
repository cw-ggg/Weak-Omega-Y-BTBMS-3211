import R5ZGrid
open R5Z.Short TBMSY TBMSY.BTBMS R4Validity
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
namespace R5Z.Entries

theorem row_27 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3],.node [[],[(0,.node [[(1,.node [])]])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (0)) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_28 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1],.node [[],[(0,.node [[(1,.node [])]])],[]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 1],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (0))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_29 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1, 1],.node [[],[(0,.node [[(1,.node [])]])],[],[]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 1, 1],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_30 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1, 2],.node [[],[(0,.node [[(1,.node [])]])],[],[(2,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 1, 2],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_31 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 1, 3],.node [[],[(0,.node [[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 1, 3],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_32 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 2],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (0))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_33 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 1],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 2, 1],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_34 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 2, 2],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_35 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 2, 3],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

end R5Z.Entries
