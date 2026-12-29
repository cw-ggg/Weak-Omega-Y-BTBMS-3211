import R5SeriesSplice

/-! 两个裸头同时保留任意共同的较早父列，复制的后缀允许非裸列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series.Grid
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (child code bare public_child pieceAt front Naked)
open R5WReselectReview (Cut)
open Layer (Points more)
noncomputable section
variable {e r x n a i j k d v u m z : ℕ} {P Q : Points} {cs b : List Column} {y : Cut}

def repeatable (cs : List Column) (u : ℕ) (c : Column) (y : Cut) :=
    (code (child y 0)).columns = cs ∧ ∀ n, (code (child y (n+1))).columns =
      splice (cs ++ [c]) (code (child y n)).columns u (cs.length-u)

theorem repetition (l : u < cs.length) {f : ℕ → List Column}
    (e : ∀ n, (code (child y n)).columns = cs ++ (List.range n).flatMap f)
    {c : Column} (a : f 0 = c :: (cs.drop (u+1)).map (raiseColumn (u+1) (cs.length-u)))
    (b : ∀ i, f (i+1) = (f i).map (raiseColumn (u+1) (cs.length-u))) : repeatable cs u c y := by
  refine ⟨by simp [e],?_⟩
  intro n
  have w : List.range' 1 n = (List.range n).map (fun i => i+1) := by
    apply List.ext_getElem <;> simp [Nat.add_comm]
  rw [e,e,splice,List.drop_append_of_le_length l,List.map_append,List.map_flatMap,
    List.range_eq_range' (n:=n+1),List.range'_succ,w,List.flatMap_cons,a,List.flatMap_map]
  simp [b]

theorem naked2 (v z : ℕ) : Naked (dbl v z) := by simp [Naked,dbl,bare,Column.entries]

theorem pieces (cs : List Column) (u d j : ℕ) (q c : Column) :
    pieceAt u d (j+1) q c cs = front u d (j+1) q c ::
      (cs.map (raiseColumn (u+1) ((j+1)*d))).map (raiseColumn (u+1) d) := by
  rw [pieceAt,List.map_map];simp [Function.comp_def,Layer.addRaised,Nat.add_mul]

theorem bare_repetition (w : (code y).columns = cs ++ [bare (u+1)])
    (p : cs[u]? = some (dbl i z)) (k : i < u) (v : z < u) : repeatable cs u (dbl i z) y := by
  have q : code y = (Expr.ofColumns cs).snoc (Column.nil.snoc (u+1) .nil) := by
    apply Scope.cols_inj;rw [w,Expr.columns,TBMSY.Band.list_columns];rfl
  have h := public_child (p:=u) (c:=dbl i z) q (naked2 _ _) (by simp [Naked,Column.entries])
    (by rw [TBMSY.Band.list_columns];exact p)
  simp only [TBMSY.Band.list_columns] at h
  refine repetition (List.getElem?_eq_some_iff.mp p).1 h ?_ ?_
  · rw [pieceAt,zero_add,one_mul];rfl
  intro j
  rw [pieces,pieceAt,List.map_cons]
  congr 1
  change dbl i z = raiseColumn (u+1) _ (dbl i z)
  rw [new_dbl,bump,if_pos k,bump,if_pos v]

theorem dbl_repetition (w : (code y).columns = cs ++ [dbl v u])
    (p : cs[u]? = some (dbl i z)) (b : z < u) : repeatable cs u (dbl v z) y := by
  have q : code y = (Expr.ofColumns cs).snoc ((bare (v+1)).snoc (u+1) .nil) := by
    apply Scope.cols_inj;rw [w,Expr.columns,TBMSY.Band.list_columns];rfl
  have h := public_child (p:=u) (c:=dbl i z) q (naked2 _ _) (by simp [Naked,bare,Column.entries])
    (by rw [TBMSY.Band.list_columns];exact p)
  simp only [TBMSY.Band.list_columns] at h
  have f (j d : ℕ) : front u d j (bare (v+1)) (dbl i z) = dbl (bump u (j*d) v) z := by
    unfold front;rw [bare,raiseColumn,Socket.bump_succ];rfl
  refine repetition (List.getElem?_eq_some_iff.mp p).1 h ?_ ?_
  · rw [pieceAt,f,zero_add,one_mul,zero_mul];simp [bump]
  intro j
  rw [pieces,pieceAt,List.map_cons,f,f,new_dbl]
  simp only [bump,if_pos b,Nat.add_mul,one_mul]
  split_ifs <;> first | omega | rfl | rw [Nat.add_assoc]

end
end R5Series.Grid
