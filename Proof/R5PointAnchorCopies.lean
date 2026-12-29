import R5PointAnchorAdd
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

noncomputable def bare (p : ℕ) : Column := .snoc .nil p .nil

noncomputable def blocks (cs : List Column) (q : Column) (w : ℕ) : ℕ → ℕ → List Column
  | _,0 => []
  | j,n+1 => raiseColumn 1 (j*w) q :: (cs.map (raiseColumn 1 ((j+1)*w)) ++ blocks cs q w (j+1) n)

noncomputable def base (w : ℕ) (q : Column) : Focus := ⟨1,w+1,q,0,false⟩

theorem cut_loop (w : ℕ) (cs : List Column) (q : Column) (j n : ℕ) :
    loop (base w q) ((Expr.ofColumns cs).snoc (q.snoc 1 .nil)) [] j n = blocks cs q w j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,blocks]
    simp [prepend,base,replace,raised_columns,TBMSY.Band.list_columns,← raised_entries,listed]

theorem cut_root {x : Expr} {cs : List Column} (e : x.columns = .nil :: cs) (q : Column) (n : ℕ) :
    Raw.fs (x.snoc (q.snoc 1 .nil)) n =
      some (.ofColumns (x.columns ++ blocks cs q x.columns.length 0 n)) := by
  rw [Raw.fs,run,Nat.zero_add,locate]
  change splice 0 (x.snoc (q.snoc 1 .nil)) (base x.columns.length q) n = _
  have src : Expr.ofColumns ((x.snoc (q.snoc 1 .nil)).columns.drop 1) =
      (Expr.ofColumns cs).snoc (q.snoc 1 .nil) := by
    apply Scope.cols_inj; simp [TBMSY.Band.list_columns,Expr.columns,e]
  have ok : ¬(1 ≤ 0 ∨ 0+(x.snoc (q.snoc 1 .nil)).columns.length < 1 ∨ x.columns.length+1 ≤ 1) :=
    by simp [Expr.columns,e]
  have empty : ((x.snoc (q.snoc 1 .nil)).columns[0]?).getD .nil = .nil := by simp [Expr.columns,e]
  simp only [splice,base,ok,ite_false,Nat.sub_zero,Nat.sub_self,empty,src,Nat.add_sub_cancel,
    Column.entries,retain]
  rw [if_neg (by simp),replace,fixed0]
  exact congrArg (fun z => some (Expr.ofColumns (x.columns ++ z))) (cut_loop _ _ _ _ _)

mutual
  theorem shifts (a b : ℕ) (x : Expr) : raise 1 a (raise 1 b x) = raise 1 (b+a) x := by
    cases x with
    | nil => rfl
    | snoc x c => rw [raise,raise,raise,shifts _ _ x,shift_cols _ _ c]
  theorem shift_cols (a b : ℕ) (c : Column) :
      raiseColumn 1 a (raiseColumn 1 b c) = raiseColumn 1 (b+a) c := by
    cases c with
    | nil => rfl
    | snoc c p x =>
      rw [raiseColumn,raiseColumn,raiseColumn,shift_cols _ _ c,shifts _ _ x]
      congr 1; unfold bump; split_ifs <;> omega
end

theorem shift_blocks (cs : List Column) (q : Column) (w j n : ℕ) :
    (blocks cs q w j n).map (raiseColumn 1 w) = blocks cs q w (j+1) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [blocks,List.map_cons,List.map_append,ih,blocks]
    simp only [List.map_map,Function.comp_def,shift_cols,Nat.add_mul,one_mul]

theorem recursion {x : Expr} {cs : List Column} (e : x.columns = .nil :: cs) (q : Column) (n : ℕ) :
    x.columns ++ blocks cs q x.columns.length 0 (n+1) = x.columns ++ q ::
      ((x.columns ++ blocks cs q x.columns.length 0 n).tail.map (raiseColumn 1 x.columns.length)) := by
  simp only [e,List.cons_append,List.tail_cons,List.map_append,shift_blocks]
  rw [blocks]
  simp [fixedCol]

open R5WReselectReview
open R5TriProbe (R)
variable {x y : Cut}

theorem step_cols (e : (code y) = (code x).snoc (bare 1))
    {cs : List Column} (h : (code x).columns = .nil :: cs) (n : ℕ) :
    (code (child y n)).columns = (code x).columns ++ blocks cs .nil (code x).columns.length 0 n := by
  rw [next_code (show Raw.fs (code y) n = _ by rw [e]; exact cut_root h .nil n),TBMSY.Band.list_columns]

theorem single_base (e : code y = (code x).snoc (bare 1))
    {cs : List Column} (h : (code x).columns = .nil :: cs) : child y 0 = x := by
  apply code_inj; apply Scope.cols_inj; rw [step_cols e h,blocks,List.append_nil]

theorem single_succ (e : code y = (code x).snoc (bare 1))
    {cs : List Column} (h : (code x).columns = .nil :: cs) (n : ℕ) :
    code (child y (n+1)) = plus (code x) (code (child y n)) := by
  apply Scope.cols_inj
  rw [step_cols e h,recursion h,plus,join,Expr.columns_append,show code (child y n) = R4Validity.enc (child y n).val.val by rfl,free_enc,raised_columns]
  change _ = (code x).columns ++ (code (child y n)).columns.map _
  simp only [step_cols e h,h,List.cons_append,List.tail_cons,List.map_cons,raiseColumn]

open Ordinal
open scoped Ordinal

theorem repeated_rank (e : code y = (code x).snoc (bare 1))
    {cs : List Column} (h : (code x).columns = .nil :: cs) (n : ℕ) :
    R (child y n) = R x * (↑n+1) := by
  induction n with
  | zero => simp [single_base e h]
  | succ n ih =>
    rw [rank_add (single_succ e h n),ih,Nat.cast_succ]
    have t : 1 + ((n : Ordinal)+1) = (n+1 : Ordinal)+1 := by
      rw [← add_assoc,← Nat.cast_one,← Nat.cast_add,Nat.add_comm,Nat.cast_add]
    exact (show R x + R x * ((n : Ordinal)+1) = R x * (1 + ((n : Ordinal)+1)) by rw [mul_add _ 1 _,mul_one]).trans
      (by rw [t])

theorem single_rank (e : code y = (code x).snoc (bare 1))
    {cs : List Column} (h : (code x).columns = .nil :: cs) : R y = R x * ω := by
  have live : Live (code y) := ⟨_,_,_,_,e⟩
  have pos : 0 < R x := by
    have ne : code x ≠ .nil := by intro m; simp [m,Expr.columns] at h
    exact lt_of_le_of_lt bot_le (smaller ne 0)
  rw [rank_limit live,← Ordinal.iSup_natCast,(isNormal_mul_right pos).map_iSup bddAbove_of_small]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    rw [repeated_rank e h,← Nat.cast_succ]
    exact Ordinal.le_iSup _ (n+1)
  · apply Ordinal.iSup_le
    intro n
    apply le_trans _ (Ordinal.le_iSup _ n)
    rw [repeated_rank e h]
    exact (isNormal_mul_right pos).monotone (self_le_add_right _ _)
end R5PointAnchor
