import R5HighLowBare

/-! 裸头的实际普通复制。零基第 j 头作控制，供体前 j 头正好被消耗。 -/
set_option autoImplicit false
namespace R5HighLow.Bare
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Relation
open LetterHeight (bump_printed)
variable {B X H : Rows} {c L n i j p x b : ℕ} {q s r : List ℕ}

def block (c L : ℕ) (q s : List ℕ) (H : Rows) (b : ℕ) : Rows :=
  (q.map (bump c (b*L)) ++ s.drop q.length) :: H.map (List.map (bump c ((b+1)*L)))

def copies (c L : ℕ) (q s : List ℕ) (H : Rows) (b n : ℕ) :=
  (List.range' b n).flatMap (block c L q s H)

theorem raise_col (r : List ℕ) (c d : ℕ) :
    raiseColumn (c+1) d (col r) = col (r.map (bump c d)) := by
  apply column_eq
  rw [LetterBridge.entries_raise,entries,entries,List.map_map,List.map_map]
  exact List.map_congr_left fun p _ => by simp [raised,entry,bump_printed,raise]

def focus (c L : ℕ) (q : List ℕ) : Focus := ⟨c+1,c+L+1,col q,0,false⟩

theorem loop_eq (c L : ℕ) (q s : List ℕ) (H : Rows) (last : Column) (b n : ℕ) :
    loop (focus c L q) ((tree H).snoc last) ((s.drop q.length).map entry) b n =
      (copies c L q s H b n).map col := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [loop,copies,List.range'_succ,List.flatMap_cons,← copies,List.map_append,ih]
    have hi (d : ℕ) : ((s.drop q.length).map entry).map (fun a => (a.1,raise (c+1) d a.2)) =
        (s.drop q.length).map entry := by rw [List.map_map]; rfl
    simp only [prepend,focus,reduceCtorEq,if_false,replace,raised_columns,columns,
      show c+L+1-(c+1)=L by omega,hi,raise_col,entries,
      block,List.map_cons,List.cons_append,List.map_map,Function.comp_def]
    rw [col,List.map_append,TBMSY.Band.list_columns]
    simp only [List.map_map,Function.comp_def,entry,raised,raise,bump_printed]

theorem expand (q : List ℕ) (e : X = B ++ s :: H) (pos : B.length = c)
    (gap : H.length + 1 = L) (n : ℕ) :
    Raw.fs (tree (X ++ [q ++ [c]])) n = some (tree (X ++ copies c L q s H 0 n)) := by
  let last := (col q).snoc (c+1) .nil
  let a := (tree X).snoc last
  have len : (tree X).columns.length = c+L := by
    rw [columns,List.length_map,e,List.length_append,List.length_cons,pos,gap]
  have eq : a.columns = (B.map col) ++ col s :: ((H.map col) ++ [last]) := by
    simp [a,Expr.columns,columns,e]
  have idx : a.columns[c]? = some (col s) := by
    rw [eq,List.getElem?_append_right (by simp [pos]),List.length_map,pos,Nat.sub_self]; rfl
  have aft : Expr.ofColumns (a.columns.drop (c+1)) = (tree H).snoc last := by
    rw [eq,List.drop_append,List.length_map,pos,Nat.add_sub_cancel_left,List.drop_succ_cons,
      List.drop_zero,List.drop_eq_nil_of_le (by simp [pos]),List.nil_append,tree,Expr.ofColumns,List.foldl_append]; rfl
  rw [snoc,push,Raw.fs,run,locate,len,Nat.zero_add]
  change splice 0 a (focus c L q) n = _
  unfold splice
  rw [if_neg (by simp [focus,a,Expr.columns,len]; omega)]
  simp only [show (focus c L q).root = c+1 from rfl,Nat.sub_zero,Nat.add_sub_cancel,
    idx,Option.getD_some,aft,reduceCtorEq,false_and,and_false,if_false]
  rw [show (focus c L q).tail - (c+1) = L by simp [focus],
    show (focus c L q).below = col q from rfl,entries,entries,skip]
  change some (replace 0 0 (loop (focus c L q) ((tree H).snoc last)
    ((s.drop q.length).map entry) 0 n) 0 ((tree X).snoc last)) = _
  rw [loop_eq,replace,fixed0,columns,tree,List.map_append]

variable {k : ℕ}
theorem copies_length (gap : H.length + 1 = L) :
    (copies c L q s H j n).length = n * L := by
  induction n generalizing j with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, List.range'_succ, List.flatMap_cons, List.length_append, ← copies, ih,
      block, List.length_cons, List.length_map, gap, Nat.succ_mul, Nat.add_comm]

theorem copies_get (gap : H.length + 1 = L) (hb : b < n) (hk : k < L) :
    (copies c L q s H 0 n)[b*L+k]? = (block c L q s H b)[k]? := by
  have r : List.range' 0 n = List.range' 0 b ++ b :: List.range' (b+1) (n-b-1) := by
    have h := List.range'_append (s := 0) (m := b) (n := n-b-1+1) (step := 1)
    rw [show b + (n-b-1+1) = n by omega, Nat.one_mul, Nat.zero_add, List.range'_succ] at h
    exact h.symm
  rw [copies, r, List.flatMap_append, ← copies, List.getElem?_append_right
    (by rw [copies_length gap]; omega), copies_length gap, Nat.add_sub_cancel_left,
    List.flatMap_cons, List.getElem?_append_left (by simpa [block,gap] using hk)]

theorem one (g : Good (X ++ [q ++ [c]])) (h : Jump X q.length c p) :
    R4Prefix.Path (tree (X ++ [q ++ [p]])) (tree (X ++ [q ++ [c]])) := by
  obtain ⟨s,d,l⟩ := h
  have e : X = X.take c ++ s :: X.drop (c+1) := by
    obtain ⟨hc,hs⟩ := List.getElem?_eq_some_iff.mp d
    rw [← hs,← List.drop_eq_getElem_cons hc,List.take_append_drop]
  have hc := (List.getElem?_eq_some_iff.mp d).choose
  have step := expand q e (List.length_take_of_le hc.le) rfl 1
  let t := q ++ s.drop q.length
  have b0 : bump c 0 = id := by funext v; simp [bump]
  rw [copies,List.range'_one,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    block,Nat.zero_mul,b0,List.map_id] at step
  have ne : tree (X ++ [q ++ [c]]) ≠ .nil := by rw [snoc]; simp
  have path := ReflTransGen.single (show Raw.Step _ _ from ⟨ne,1,step⟩)
  have cut := R4Prefix.columns (y:=tree (X ++ [t])) (R4Prefix.generated g path)
    (by rw [columns,columns]; exact List.IsPrefix.map _ (by simp [t]))
  have down := cut.trans path
  have gen := R4Prefix.generated g down
  rw [snoc] at gen down
  rw [snoc,push]
  apply Relation.ReflTransGen.trans _ down
  apply R4Prefix.heads gen (by simp)
  rw [Column.entries,entries,entries]
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp l
  rw [show t = q ++ p :: s.drop (q.length+1) by rw [← he,← List.drop_eq_getElem_cons hl]]
  simp [entry]
end R5HighLow.Bare
