import R5SeriesFigureRun

/-! 双头第二父号为零时，按前缀长度恢复产生接缝的末列。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr next_run)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (dbl)
open TBMSY.BTBMS.NER.Raw

structure Last (j : ℕ) (p : Data) : Prop where
  wide : 3 ≤ j
  len : width p = j+1
  mark : (cols p)[j]? = some (dbl (j-1) 0)
  path : ∃ K, Reach K p

def undoY (s : List ℕ) (j : ℕ) := s.take (j+2) ++ [(s[j+2]?.getD 0)+1]

def undoB (x : BTBMS.Forest) (j : ℕ) : BTBMS.Forest :=
  .node (x.cols.take j ++ [[(j-1,.empty),(0,.empty)]])

namespace Last
variable {p : Data} {K n j : ℕ}

theorem info (h : Last j p) : ∃ y x, p = raw y x ∧ (board y).n = j+2+1 ∧
    (board y).Peak (j+2) Grid.H 2 ∧ ∃ cs,
    (TBMS.Native.Column.nil :: cs).length = j ∧
    (code x).columns = (.nil :: cs) ++ [dbl (j-1) 0] := by
  obtain ⟨l,w,e,K,g⟩ := h
  obtain ⟨y,x,rfl,t⟩ := g.good
  change (code x).columns.length = j+1 at w
  change (code x).columns[j]? = _ at e
  obtain ⟨r,m,u,_,_,f⟩ := t.atCol (j:=j) (by omega) (by omega)
  rw [e] at f
  cases f
  obtain ⟨_,t',_⟩ := (t.take l).trace
  obtain ⟨_,cs,o,_⟩ := t'.safe
  refine ⟨y,x,rfl,by rw [t.len,w],u.peak,cs,?_,?_⟩
  · rw [← o,List.length_take];omega
  have k := List.take_succ_eq_append_getElem (l:=(code x).columns) (i:=j) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at e
  rw [← w,List.take_length,Option.some.inj e,o] at k;exact k

theorem weak (h : Last j p) (n : ℕ) :
    (next p (n+1)).1.length = (n+1+1)*j + 2 ∧ undoY (next p (n+1)).1 j = p.1 := by
  obtain ⟨y,x,rfl,w,q,_⟩ := h.info
  rw [raw_next]
  change (OmegaY.PTO.child y (n+1)).val.val.length = _ ∧
    undoY (OmegaY.PTO.child y (n+1)).val.val j = y.val.val
  constructor
  · have u := congrArg Table.n (native y w q (n+1))
    rw [board,code_n,term_n,border,Nat.add_sub_cancel] at u
    rw [Nat.succ_mul (n+1)]
    unfold OmegaY.Normalization.Scale.len at u;omega
  rw [board,code_n] at w
  obtain ⟨m,e⟩ := split_word w
  have z := show (y.val.val.take (j+2)).length = j+2 by
    rw [List.length_take];unfold OmegaY.Normalization.Scale.len at w;omega
  have v : 1 < m+1 := by
    by_contra! a
    obtain rfl : m=0 := by omega
    have s := at_one e
    rw [z] at s;exact s q.bit
  obtain ⟨t⟩ := OmegaY.PTO.prepare_word (e ▸ y.val.property) v
  have u := next_run y.val (n+1)
  rw [e] at u
  obtain ⟨ys,b⟩ := t.decremented_prefix_of_expand v (Nat.succ_pos _) u
  change _ = (OmegaY.PTO.child y (n+1)).val.val at b
  rw [undoY,← b,List.append_assoc,List.take_append_of_le_length z.ge,List.take_of_length_le z.le,
    List.getElem?_append_right z.le,z,Nat.sub_self]
  exact e.symm

theorem ordinary (h : Last j p) (n : ℕ) :
    width (next p n) = (n+1)*j ∧ undoB (next p n).2 j = p.2 := by
  obtain ⟨y,x,rfl,_,_,cs,z,e⟩ := h.info
  let u := TBMS.Native.Expr.ofColumns (.nil :: cs)
  have a : u.columns = .nil :: cs := TBMSY.Band.list_columns _
  have o : code x = u.snoc (dbl (j-1) 0) := by
    apply Scope.cols_inj;rw [e,TBMS.Native.Expr.columns,a]
  have b := R5PointAnchor.cut_root a (R5PointAnchor.bare (j-1+1)) n
  change TBMSY.BTBMS.NER.Raw.fs (u.snoc (dbl (j-1) 0)) n = _ at b
  rw [← o] at b
  have k := R5PointAnchor.next_code b
  rw [raw_next]
  constructor
  · change (code (child x n)).columns.length = _
    rw [k,TBMSY.Band.list_columns,List.length_append,a,z,Program.len_blocks,
      show cs.length+1=j from z,Nat.succ_mul,add_comm]
  apply R4Validity.enc_injective
  apply Scope.cols_inj
  change (R4Validity.enc (undoB (child x n).val.val j)).columns = (code x).columns
  rw [undoB,R4Validity.columns,BTBMS.Tree.cols,List.map_append,List.map_take,← R4Validity.columns]
  change (code (child x n)).columns.take j ++ _ = _
  rw [k,TBMSY.Band.list_columns,a,List.take_append_of_le_length z.ge,List.take_of_length_le z.le,e]
  simp only [List.map_cons,List.map_nil,R4Validity.col,R4Validity.cell,R4Validity.enc_empty];rfl

end Last
end R5Series.Figure
