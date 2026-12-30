import R5SeriesFigureEcho

/-! 任意公开尾列可原样重复，两边恰为单头的同下标孩子。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Nest.Floor
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr Expr)
open R5PointAnchor (code child Naked)
open R5WReselectReview (Cut)
open Grid (Stamp dbl)
open TBMSY.BTBMS.NER.Raw
variable {x z : Cut} {v u : GeneratedExpr} {i j K r m n : ℕ} {p : Data}

def many (p : Data) (n : ℕ) : Data :=
  (p.1 ++ List.replicate n (p.1.getLast?.getD 0),
    .node (p.2.cols ++ List.replicate n (p.2.cols.getLast?.getD [])))

theorem weak (h : single (Figure.raw v x) = Figure.raw u z) (w : len v.val = i+1) (l : 0 < i)
    (c : board v G 0 i) : (board u).Peak (i+1) G i ∧ (board u).take (i+1) = board v ∧
    (board u).n = i+1+1 := by
  have e : u.val.val = v.val.val ++ [v.val.val.getLast?.getD 0 + 1] := (congrArg Prod.fst h).symm
  have a : u.val = snoc v.val (by omega) (v.val.val.getLast?.getD 0) := Subtype.ext e
  refine ⟨?_,?_,?_⟩
  · obtain ⟨s,d,k,b,f⟩ := Digit.Adjacent.split w l
    unfold board at c ⊢
    rw [f] at c
    have u0 : 0 < len (snoc s d k) := by rw [snoc_len];omega
    have t := twin_peak d k u0 (by rw [b];exact c)
    have g : u.val = snoc (snoc s d k) u0 (k+1) := by
      apply Subtype.ext
      rw [e,f];simp [snoc]
    rw [g,← b,← snoc_len s d k];exact t
  · have t : OmegaY.Expansion.Dynamics.take u.val (i+1) = v.val := by
      apply Subtype.ext
      change u.val.val.take _ = _
      rw [e,← w,len,List.take_left]
    rw [board,← code_take,t];rfl
  rw [board,code_n,a,snoc_len,w]

theorem ordinary_col (h : single (Figure.raw v x) = Figure.raw u z)
    (d : (code x).columns.length = j+1) : code z = (code x).snoc (R5PointAnchor.bare (j+1)) := by
  have w : x.val.val.cols.length = j+1 := by rw [R5PointAnchor.code,R4Validity.columns,List.length_map] at d;exact d
  have e : z.val.val = .node (x.val.val.cols ++ [[(x.val.val.cols.length-1,.empty)]]) :=
    (congrArg Prod.snd h).symm
  apply Scope.cols_inj
  rw [R5PointAnchor.code,e,R4Validity.columns,BTBMS.Tree.cols,w,List.map_append,← R4Validity.columns,TBMS.Native.Expr.columns]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty,
    Nat.add_sub_cancel];rfl

theorem ordinary_copy (h : code z = (code x).snoc (R5PointAnchor.bare (j+1)))
    (w : (code x).columns.length = j+1) (g : (code x).columns[j]? = some (dbl r m)) (n : ℕ) :
    (code (child z n)).columns = (code x).columns ++ List.replicate n (dbl r m) := by
  have c : Naked (dbl r m) := by simp [Naked,dbl,R5PointAnchor.bare,TBMS.Native.Column.entries]
  rw [R5PointAnchor.public_child (p:=j) (q:=.nil) h c
    (by simp [Naked,TBMS.Native.Column.entries]) g,List.drop_eq_nil_of_le w.le]
  have t : (fun i => R5PointAnchor.pieceAt j ((code x).columns.length-j) i .nil (dbl r m) []) =
      fun _ => [dbl r m] := by funext i;rfl
  rw [t]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ'];rfl

theorem many_cols (w : (code x).columns.length = j+1) (g : (code x).columns[j]? = some (dbl r m))
    (n : ℕ) : cols (many (Figure.raw v x) n) = (code x).columns ++ List.replicate n (dbl r m) := by
  rw [R5PointAnchor.code,R4Validity.columns,List.length_map] at w
  rw [R5PointAnchor.code,R4Validity.columns,List.getElem?_map] at g
  obtain ⟨c,h,e⟩ := Option.map_eq_some_iff.mp g
  rw [cols,many,R4Validity.columns,BTBMS.Tree.cols,List.map_append,List.map_replicate]
  change x.val.val.cols.map R4Validity.col ++ List.replicate n
    (R4Validity.col (x.val.val.cols.getLast?.getD [])) = _
  rw [List.getLast?_eq_getElem?,w,Nat.add_sub_cancel,h,Option.getD_some,e,← R4Validity.columns];rfl

theorem result (s : Shape K (board v) (code x).columns) (w : (code x).columns.length = j+1)
    (h : (board u).Peak (j+2+1) G (j+2)) (p : (board u).take (j+2+1) = board v)
    (a : Attached (board u) 0 2) (b : Stamp (board v) (j+2) (r+2) (m+2))
    (l : Public r) (c : Public m) (n : ℕ) :
    Shape K (term h n) ((code x).columns ++ List.replicate n (dbl r m)) := by
  have d := s.wide
  have z := a.next h (by omega) n
  have f : (term h n).take (j+2+1) = board v := by rw [term_cut _ _ le_rfl,p]
  refine ⟨by rw [List.length_append];omega,?_,?_,?_,?_,z,?_⟩
  · rw [term_n,border,Nat.add_sub_cancel_left,Nat.mul_one,List.length_append,w,List.length_replicate];omega
  · rw [← take_take _ (by omega : 5 ≤ j+2+1),f,s.beginY]
  · rw [List.take_append_of_le_length d,s.beginB]
  · exact fun ⦃_ _ _⦄ i y v => ⟨((z (Nat.zero_le _) i y (bound v)).mp v).1,Nat.one_pos⟩
  intro i lo hi
  rw [List.length_append,List.length_replicate] at hi
  rcases lt_or_ge i (code x).columns.length with k|k
  · refine (s.atCol lo k).change ?_ (List.getElem?_append_left k)
    rw [← f];exact take_same _ _ (by omega)
  have t := copies (i:=i+2) (n:=n) h (by omega) (by omega)
  have b' := b.same (B:=board u) (by rw [← p];exact take_same _ _ (Nat.lt_succ_self _))
  have o : Stamp (term h n) (i+2) (r+2) (m+2) :=
    ⟨b'.root,b'.order,t.last.mp b'.low,t.last.mp b'.high,fun g => b'.limit (t.last.mpr g)⟩
  exact ⟨_,_,o,l,c,by rw [List.getElem?_append_right k,List.getElem?_replicate,if_pos (by omega)]⟩

theorem repeats (a : Reach K p) (n : ℕ) : next (single p) n = many p n ∧ Good K (many p n) := by
  obtain ⟨u,z,h,e⟩ := single_matched a
  obtain ⟨v,x,rfl,s⟩ := a.good
  have w := s.wide
  obtain ⟨j,d⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (code x).columns.length ≠ 0)
  obtain ⟨r,m,q,l,c,g⟩ := s.atCol (j:=j) (by omega) (by omega)
  have y : len v.val = j+2+1 := (code_n _).symm.trans (s.len.trans (by omega))
  have k := (s.attached le_rfl (by decide) (show 2 ≤ j+2 by omega) (by rw [s.len];omega)).mpr
    (show G=G ∧ 0=0 from ⟨rfl,rfl⟩)
  obtain ⟨b,t,z0⟩ := weak h y (by omega) k
  have a1 := ordinary_copy (ordinary_col h d) d g n
  have a2 := echo b (by omega) t.symm (fun i => (OmegaY.PTO.child u i).val)
    (native u z0 b) n
  have a3 : next (single (Figure.raw v x)) n = many (Figure.raw v x) n := by
    rw [h,raw_next]
    refine Prod.ext a2 (R4Validity.enc_injective (Scope.cols_inj ?_))
    exact a1.trans (many_cols d g n).symm
  refine ⟨a3,?_⟩
  rw [← a3,h,raw_next]
  exact ⟨_,_,rfl,by rw [native u z0 b,a1];exact result s d b t e.attached q l c n⟩

end R5Series.Figure.Nest.Floor
