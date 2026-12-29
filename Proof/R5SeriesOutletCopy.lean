import R5SeriesOutlet

/-! 裸头出口暴露时，把双裸头连同后段作为一个复制单元。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series.Outlet
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open R5PointAnchor R5WReselectReview
noncomputable section
variable {a b x y : Cut} {u : Exit} {r i : ℕ} {s : Expr}

mutual
  theorem shift_word (r m : ℕ) (s : Expr) :
      raise r m ((Exit.mk r).word s) = (Exit.mk (r+m)).word s := by
    cases s with
    | nil => rfl
    | snoc s c => rw [Exit.word,Exit.word,raise,shift_word _ _ s,shift_col _ _ c]
  theorem shift_cells (r m : ℕ) (c : Column) :
      raiseColumn r m ((Exit.mk r).cells c) = (Exit.mk (r+m)).cells c := by
    cases c with
    | nil => rfl
    | snoc c v t =>
      rw [Exit.cells,Exit.cells,raiseColumn,shift_word _ _ t,shift_cells _ _ c]
      simp [bump,add_assoc]
  theorem shift_col (r m : ℕ) (c : Column) :
      raiseColumn r m ((Exit.mk r).column c) = (Exit.mk (r+m)).column c := by
    cases c with
    | nil => simp [Exit.column,Exit.z,bare,raiseColumn,raise,bump]
    | snoc c v t =>
      rw [Exit.column,Exit.column,raiseColumn,shift_word _ _ t,shift_cells _ _ c]
      simp [bump,add_assoc]
end

theorem lengths (p s : Expr) : (attach p s).columns.length = p.columns.length+(s.columns.length+1) := by
  rw [attach,Expr.columns_append,Exit.cols,List.length_append,size,List.length_map];omega

def seg (p s : Expr) (j : ℕ) := duo :: s.columns.map
    (Exit.mk (p.columns.length+(j*(s.columns.length+1))+1)).column

theorem seg_size (p s : Expr) (n : ℕ) : ((List.range n).flatMap (seg p s)).length = n*(s.columns.length+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul];simp [seg]

theorem copies (e : code y = attach (code a) (code x)) (z : code x = s.snoc .nil) (n : ℕ) :
    (code (child y n)).columns = (attach (code a) s).columns ++
      (List.range n).flatMap (fun j => seg (code a) s (j+1)) := by
  let p := code a
  let d := p.columns.length
  have b : code y = (attach p s).snoc (bare (d+1)) := by rw [e,z,attach,Exit.word,Expr.append_snoc];rfl
  have g : (attach p s).columns[d]? = some duo := by
    rw [attach,Expr.columns_append,List.getElem?_append_left (by rw [size];exact Nat.lt_succ_self _),ext,
      Expr.columns,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have t := public_child (p:=d) (q:=.nil) (c:=duo) b
    (by simp [Naked,duo,bare,Column.entries]) (by simp [Naked,Column.entries]) g n
  rw [t]
  apply congrArg (List.append _)
  have l : (attach p s).columns.drop (d+1) = s.columns.map (Exit.mk (d+1)).column := by
    rw [attach,Expr.columns_append,List.drop_append,Exit.cols,size,List.drop_eq_nil_of_le (show (ext p).columns.length ≤ d+1 from (size p).le),
      show d+1 - (p.columns.length+1) = 0 from Nat.sub_self _,List.drop_zero,List.nil_append]
  apply congrArg (fun f => (List.range n).flatMap f)
  funext j
  rw [pieceAt,l,lengths,Nat.add_sub_cancel_left,seg,List.map_map]
  have u : front d (s.columns.length+1) j .nil duo = duo := rfl
  rw [u]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro c _
  dsimp only [Function.comp_apply]
  rw [shift_col,show d+1+(j+1)*(s.columns.length+1) = p.columns.length+(j+1)*(s.columns.length+1)+1 by unfold d;omega]

theorem empty_base (e : code y = attach (code a) (code x)) (z : code x = s.snoc .nil) :
    code (child y 0) = attach (code a) (code (child x 0)) := by
  apply cols_inj;rw [copies e z,drop _ z];simp

theorem empty_more (e : code y = attach (code a) (code x)) (z : code x = s.snoc .nil) (n : ℕ) :
    code (child y (n+1)) = attach (code (child y n)) (code (child x 0)) := by
  have w : ((List.range n).flatMap (fun j => seg (code a) s (j+1))).length = n*(s.columns.length+1) := by
    clear e z
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul];simp [seg]
  have l : (code (child y n)).columns.length = (code a).columns.length + (n+1)*(s.columns.length+1) := by
    rw [copies e z,List.length_append,w,lengths,Nat.succ_mul];omega
  apply cols_inj
  rw [copies e z,List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc,
    ← copies e z n,drop _ z,attach,Expr.columns_append,ext,Expr.columns,
    Exit.cols,l,List.append_assoc,seg]
  rfl

theorem empty_live (e : code y = attach (code a) (code x)) (z : code x = s.snoc .nil) : Live (code y) := by
  rw [e,z,attach,Exit.word,Expr.append_snoc];exact ⟨_,_,_,_,rfl⟩

end
end R5Series.Outlet
