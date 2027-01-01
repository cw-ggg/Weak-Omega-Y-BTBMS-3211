import R5ZGrid
open R5Z.Short TBMSY TBMSY.BTBMS R4Validity
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
namespace R5Z.Entries

theorem row_36 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 4],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node []),(2,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 2, 4],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_37 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 2, 5],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 2, 5],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_38 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 3],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (0))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_39 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3, 1],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 3, 1],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_40 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3, 2],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 3, 2],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_41 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 3, 3],.node [[],[(0,.node [[(1,.node [])]])],[(0,.node [[(2,.node [])]])],[(0,.node [[(3,.node [])]])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 3, 3],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_42 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 4],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 4],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (0))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_43 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 4, 1],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])],[]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 4, 1],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_44 : R5Translator.Succeeds R5Z.Compare.reference ([1, 3, 4, 2],.node [[],[(0,.node [[(1,.node [])]])],[(1,.node [])],[(0,.node [])]]) := by
  let s : ZeroY.Expr := ⟨[1, 3, 4, 2],by simp [ZeroY.Legal]⟩
  apply pair (s:=s)
  · simp only [Digits.inside,show s.values.length = Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))) by rfl,Digits.walkTo,top_eq]
    unfold s
    decide +kernel
  · simp only [s,enc_node,List.map_cons,List.map_nil,col,cell,TBMS.Native.Expr.ofColumns,TBMS.Native.Column.ofEntries,List.foldl_cons,List.foldl_nil,toT,BTBMS.read,localize,column,readRaw_eq]
    decide +kernel

theorem row_178 : R5Translator.Succeeds R5Z.Compare.reference ([1, 4, 1, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  R5Z.Compare.seed_table [(1,0),(0,0)] (by decide)

theorem row_988 : R5Translator.Succeeds R5Z.Compare.reference ([1, 5, 1, 3],.node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],[],[(2,.node [[(3,.node [])]])]]) :=
  R5Z.Compare.seed_table [(2,0),(0,0)] (by decide)

end R5Z.Entries
