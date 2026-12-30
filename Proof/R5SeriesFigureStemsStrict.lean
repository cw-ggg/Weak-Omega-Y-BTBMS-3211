import R5SeriesFigureStems

/-! 原程序的精确交集。公开宽度三的单头和重复对应末 5 和它的各个孩子。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Nest.Floor
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Series.Ord (Mk Jk)
open Grid (dbl)
open R5Translator (stems blocks)
variable {K k j i m n : ℕ} {p q : Data}

theorem wide (p : Data) : width p = p.2.cols.length := by rw [width,cols,R4Validity.columns,List.length_map]

theorem only (h : Block k false q) (g : (cols q)[3]? = some (dbl 2 m)) :
    Reach k q ∨ ∃ i, First i q ∧ i+2 ≤ width q := by
  cases h with
  | figure a => exact .inl a
  | cap =>
    rw [Power.raw_cap] at g
    change (code (Mk _)).columns[3]? = _ at g
    rw [Ord.codeM,TBMS.Native.Expr.columns,Ord.Jcols] at g;cases g
  | row i =>
    rw [Power.raw_row] at g
    change (code (orow _ _)).columns[3]? = _ at g
    rw [orow,Ord.M_children,Ord.Jcols] at g
    cases i with
    | zero => cases g
    | succ i => rw [List.replicate_succ] at g;cases g
  | @attach _ j p q b r t _ =>
    refine .inr ⟨_,Nest.first b _,?_⟩
    rw [wide];exact (Nat.add_le_add_left t.inner.columns.1 j).trans_eq ((Axis.site b r).measure t.inner).symm

theorem single_cols (p : Data) : cols (single p) =
    cols p ++ [R5PointAnchor.bare (width p-1+1)] := by
  rw [cols,single,R4Validity.columns,BTBMS.Tree.cols,List.map_append,← R4Validity.columns,wide]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

theorem third (a : Reach K p) (w : 3 < width p) (h : cols p <+: cols q) :
    (cols q)[3]? = some (dbl 2 (top p 3)) := by
  obtain ⟨_,f⟩ := h
  rw [← f,List.getElem?_append_left w];exact a.adjacent le_rfl w

theorem single_new (a : Reach K p) (w : 3 < width p) : ¬ Block k false (single p) := by
  intro t
  have f : First (width p) (single p) := by
    refine ⟨w.le,?_,?_⟩
    · rw [single_cols,List.getElem?_append_right (show (cols p).length ≤ width p from le_rfl)]
      change [(R5PointAnchor.bare _)][(cols p).length - (cols p).length]? = _
      rw [Nat.sub_self,show width p-1+1 = width p by omega];rfl
    intro i l b
    rw [single_cols,List.getElem?_append_left b]
    exact ⟨_,_,a.adjacent l b⟩
  rcases only t (third a w (by rw [single_cols];exact List.prefix_append _ _)) with u|⟨i,r,v⟩
  · exact f.not_reach u
  have h := f.not_later r
  have m : width (single p) = width p + 1 := by rw [width,single_cols,List.length_append];rfl
  omega

theorem duplicate (a : Reach K p) (w : 3 < width p) (n : ℕ) :
    ∃ r m, r+1 < width p ∧ cols (many p (n+1)) = cols p ++ List.replicate (n+1) (dbl r m) := by
  obtain ⟨v,x,rfl,s⟩ := a.good
  change 3 < (code x).columns.length at w
  obtain ⟨j,d⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (code x).columns.length ≠ 0)
  obtain ⟨r,m,b,_,_,f⟩ := s.atCol (j:=j) (by omega) (by omega)
  have l := OmegaY.Normalization.Scale.Table.lt b.low
  exact ⟨r,m,by change r+1 < (code x).columns.length;omega,many_cols d f _⟩

theorem many_new (a : Reach K p) (w : 3 < width p) (n : ℕ) : ¬ Block k false (many p (n+1)) := by
  intro t
  obtain ⟨r,m,v,e⟩ := duplicate a w n
  rcases only t (third a w (by rw [e];exact List.prefix_append _ _)) with u|⟨i,f,h⟩
  · have d : width p < width (many p (n+1)) := by
      rw [width,width,e,List.length_append,List.length_replicate];omega
    have k := u.adjacent w.le d
    rw [e,List.getElem?_append_right (show (cols p).length ≤ width p from le_rfl)] at k
    change (List.replicate (n+1) (dbl r m))[(cols p).length-(cols p).length]? = _ at k
    rw [Nat.sub_self,List.replicate_succ,List.getElem?_cons_zero] at k
    have eq := (TBMS.Native.Column.snoc.inj (TBMS.Native.Column.snoc.inj (Option.some.inj k)).1).2.1
    omega
  obtain ⟨v,x,g,s⟩ := (repeats a (n+1)).2
  have y := f.single
  have b := f.wide
  rw [g] at y h
  change i+2 ≤ (code x).columns.length at h
  obtain ⟨_,_,_,_,_,r⟩ := s.atCol (j:=i) (by omega) (by omega)
  have z := y.symm.trans r;cases z

theorem start_single (K : ℕ) : single (Power.row K 0) = Power.cap K := by
  have s := Axis.size (Axis.base (K:=K) 0)
  apply Prod.ext
  · rfl
  rw [single,s.2]
  change BTBMS.Tree.node ((Program.header K ++ [Program.D]) ++ [[(2,.empty)]]) = _
  rw [List.append_assoc];rfl

theorem many_zero (p : Data) : many p 0 = p := by
  rcases p with ⟨_,⟨_⟩⟩;simp [many,BTBMS.Tree.cols]

theorem common_single (a : Reach K p) : (∃ k, Block k false (single p)) ↔ width p = 3 := by
  constructor
  · rintro ⟨k,t⟩;exact a.good.wide.eq_or_lt.elim Eq.symm (fun w => (single_new a w t).elim)
  intro w
  rw [Block.endpoint a w,start_single];exact ⟨K,.cap⟩

theorem common_many (a : Reach K p) (n : ℕ) :
    (∃ k, Block k false (many p n)) ↔ width p = 3 ∨ n = 0 := by
  cases n with
  | zero => rw [many_zero];exact iff_of_true ⟨_,.figure a⟩ (.inr rfl)
  | succ n =>
    refine ⟨?_,?_⟩
    · rintro ⟨k,t⟩
      exact .inl (a.good.wide.eq_or_lt.elim Eq.symm (fun w => (many_new a w n t).elim))
    rintro (w|w)
    · rw [← (repeats a _).1,Block.endpoint a w,start_single,Power.cap_child]
      exact ⟨K,.row _⟩
    contradiction

def Added (q : Data) := ∃ K p, Reach K p ∧ 3 < width p ∧ (q = single p ∨ ∃ n, q = many p (n+1))

theorem exactly (q : Data) : Full q ∧ ¬ (∃ k, Block k false q) ↔ Added q := by
  constructor
  · rintro ⟨h,b⟩
    cases h.resolve_left b with
    | @tip K p a =>
      exact ⟨K,p,a,a.good.wide.lt_of_ne (fun w => b ((common_single a).mpr w.symm)),.inl rfl⟩
    | @repeatAt K p a n =>
      have w := mt (common_many a n).mpr b
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun u => w (.inr u))
      exact ⟨K,p,a,a.good.wide.lt_of_ne (fun e => w (.inl e.symm)),.inr ⟨i,rfl⟩⟩
  rintro ⟨K,p,a,h,rfl|⟨n,rfl⟩⟩
  · exact ⟨.inr (.tip a),fun ⟨_,u⟩ => single_new a h u⟩
  exact ⟨.inr (.repeatAt a _),fun ⟨_,u⟩ => many_new a h n u⟩

theorem difference (q : Data) :
    Paired q ∧ blocks.toOrdinary q.1 = none ∧ blocks.toWeak q.2 = none ↔ Added q := by
  rw [← exactly]
  constructor
  · rintro ⟨⟨a,_⟩,b,_⟩
    refine ⟨(full_graph _ _).mp a,fun e => ?_⟩
    have s : blocks.toOrdinary q.1 = some q.2 := (Block.graph _ _).mpr e
    rw [b] at s;contradiction
  rintro ⟨h,t⟩
  have a := pair h
  refine ⟨a,?_,?_⟩
  · by_contra e
    obtain ⟨x,g⟩ := Option.ne_none_iff_exists'.mp e
    obtain rfl : q.2 = x := (a.2.2.identify (blocks.sound g)).mp rfl
    exact t ((Block.graph _ _).mp g)
  by_contra e
  obtain ⟨s,g⟩ := Option.ne_none_iff_exists'.mp e
  have f := (blocks.inverse _ _).mpr g
  obtain rfl : q.1 = s := (a.2.2.identify (blocks.sound f)).mpr rfl
  exact t ((Block.graph _ _).mp f)

end R5Series.Figure.Nest.Floor
