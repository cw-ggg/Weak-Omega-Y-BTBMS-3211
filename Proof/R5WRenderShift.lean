import R5WRenderCode
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRender
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open R5WKeys (column expr Token Tape spool spool_cells traverse traverse_eq tape)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g h a b : Raw.Func}
open R5WHistory (diff diff_pr diff_std move_pr first_move)
abbrev liftTo (i t x : N) := R.left (R5WHistory.move R (R.S i) (diff R (R.pair t i)) x)
variable {q r : Raw.Func}

def SameNo (i t p q : N) := diff R (R.pair p i) = diff R (R.pair q t) ∧
  ((p ≤ i ∧ q = p) ∨ (i < p ∧ t < q))

def Twin (i t v w : N) := len R v = len R w ∧ ∀ k < len R v,
  R.left (get R v k) = R.left (get R w k) ∧ SameNo R i t (R.right (get R v k)) (R.right (get R w k))

def ChangeCol (i t a b : N) := Twin R i t (column R a) (column R b) ∧
  len R a = len R b ∧ ∀ j < len R a, SameNo R i t (R.left (get R a j)) (R.left (get R b j)) ∧
    Twin R i t (expr R (R.right (get R a j))) (expr R (R.right (get R b j)))

def Raised (i t x y : N) := Twin R i t (expr R x) (expr R y) ∧
  len R x = len R y ∧ ∀ j < len R x, ChangeCol R i t (get R x j) (get R y j)

theorem no_pr (u : Raw.PR f) (v : Raw.PR g) (p : Raw.PR a) (s : Raw.PR b) :
    Raw.PRPred (fun A z => SameNo A (f A z) (g A z) (a A z) (b A z)) := by
  have e := (diff_pr.comp (p.pair u)).eq (diff_pr.comp (s.pair v))
  refine (e.and (((u.lt p).neg.and (s.eq p)).or ((u.lt p).and (v.lt s)))).of_iff ?_
  intro M _ _ V B n
  simp only [SameNo,not_lt]

theorem twin_pr (u : Raw.PR f) (v : Raw.PR g) (p : Raw.PR a) (s : Raw.PR b) :
    Raw.PRPred (fun A z => Twin A (f A z) (g A z) (a A z) (b A z)) := by
  have k := Raw.PR.id.left
  have x := get_pr (p.comp k) Raw.PR.id.right
  have y := get_pr (s.comp k) Raw.PR.id.right
  have l := (x.left.eq y.left).and (no_pr (u.comp k) (v.comp k) x.right y.right)
  refine (((len_pr p).eq (len_pr s)).and (l.allBound (len_pr p))).of_iff ?_
  intro M _ _ V B n
  simp only [Twin,B.left_pair,B.right_pair]

theorem change_pr (u : Raw.PR f) (v : Raw.PR g) (p : Raw.PR a) (s : Raw.PR b) :
    Raw.PRPred (fun A z => ChangeCol A (f A z) (g A z) (a A z) (b A z)) := by
  have k := Raw.PR.id.left
  have x := get_pr (p.comp k) Raw.PR.id.right
  have y := get_pr (s.comp k) Raw.PR.id.right
  have l := (no_pr (u.comp k) (v.comp k) x.left y.left).and
    (twin_pr (u.comp k) (v.comp k) (word_pr.comp x.right) (word_pr.comp y.right))
  refine ((twin_pr u v (col_pr.comp p) (col_pr.comp s)).and
    (((len_pr p).eq (len_pr s)).and (l.allBound (len_pr p)))).of_iff ?_
  intro M _ _ V B n
  simp only [ChangeCol,B.left_pair,B.right_pair]

theorem raised_pr (u : Raw.PR f) (v : Raw.PR g) (p : Raw.PR a) (s : Raw.PR b) :
    Raw.PRPred (fun A z => Raised A (f A z) (g A z) (a A z) (b A z)) := by
  have k := Raw.PR.id.left
  have l := change_pr (u.comp k) (v.comp k) (get_pr (p.comp k) Raw.PR.id.right) (get_pr (s.comp k) Raw.PR.id.right)
  refine ((twin_pr u v (word_pr.comp p) (word_pr.comp s)).and
    (((len_pr p).eq (len_pr s)).and (l.allBound (len_pr p)))).of_iff ?_
  intro M _ _ V B n
  simp only [Raised,B.left_pair,B.right_pair]

open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

def tint (i t : ℕ) (w : Token) : Token := (w.1,bump (i+1) (t-i) w.2)

theorem tinted (i t : ℕ) (x : Expr) : traverse (raise (i+1) (t-i) x) = (traverse x).map (tint i t) := by
  rw [traverse_eq,traverse_eq,raised_columns,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro c hc
  simp only [List.map_cons,List.map_append,List.map_nil,tape,raised_entries,List.flatMap_map,List.map_flatMap]
  have zero (n : ℕ) : tint i t (n,0) = (n,0) := by simp [tint,bump]
  simp only [zero]
  congr 2
  apply List.flatMap_congr
  intro e he
  simp only [raised,tinted i t e.2];rfl
termination_by ec x
decreasing_by exact (lt_entry _ _ he).trans (lt_column _ _ hc)

theorem tint_col (i t : ℕ) (c : Column) : tape (raiseColumn (i+1) (t-i) c) = (tape c).map (tint i t) := by
  rw [tape,tape,raised_entries,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro e _
  simp only [raised,List.map_cons,List.map_append,List.map_nil,tinted]
  have zero : tint i t (0,0) = (0,0) := by simp [tint,bump]
  rw [zero];rfl

theorem no_std {i t : ℕ} (l : i ≤ t) (p : ℕ) : SameNo StdM i t p (bump (i+1) (t-i) p) := by
  rw [SameNo,diff_std,diff_std,bump]
  split <;> omega

theorem twin_std {i t : ℕ} (l : i ≤ t) (s : Tape) : Twin StdM i t (spool s) (spool (s.map (tint i t))) := by
  simp only [Twin,len_std,spool_cells,List.length_map,true_and,get_std,List.getD_eq_getElem?_getD,List.getElem?_map]
  intro k h
  rw [List.getElem?_eq_getElem h,Option.map_some,Option.map_some,Option.map_some,Option.getD_some,Option.getD_some]
  generalize s[k] = w
  change StdM.left (StdM.pair w.1 w.2) = StdM.left (StdM.pair w.1 (tint i t w).2) ∧
    SameNo StdM i t (StdM.right (StdM.pair w.1 w.2)) (StdM.right (StdM.pair w.1 (tint i t w).2))
  rw [StdM.left_pair,StdM.left_pair,StdM.right_pair,StdM.right_pair]
  exact ⟨rfl,no_std l _⟩

theorem change_std {i t : ℕ} (l : i ≤ t) (c : Column) :
    ChangeCol StdM i t (encode c) (encode (raiseColumn (i+1) (t-i) c)) := by
  simp only [ChangeCol,column,compute_std,ofNat_encode,tint_col,len_col,raised_entries,List.length_map]
  refine ⟨twin_std l _,trivial,?_⟩
  intro j h
  rw [get_col _ _ h,get_col _ _ (by rw [raised_entries,List.length_map];exact h)]
  simp only [raised_entries,List.getElem_map,raised]
  generalize c.entries[j] = w
  let z := StdM.pair w.1 (encode w.2)
  let y := StdM.pair (bump (i+1) (t-i) w.1) (encode (raise (i+1) (t-i) w.2))
  change SameNo _ _ _ (StdM.left z) (StdM.left y) ∧ Twin _ _ _ (expr _ (StdM.right z)) (expr _ (StdM.right y))
  simp only [z,y,StdM.left_pair,StdM.right_pair,expr,compute_std,ofNat_encode,tinted]
  exact ⟨no_std l _,twin_std l _⟩

theorem raised_std {i t : ℕ} (l : i ≤ t) (x : ℕ) : Raised StdM i t x (liftTo StdM i t x) := by
  obtain ⟨e,rfl⟩ : ∃ e : Expr, encode e = x := ⟨_,encode_ofNat _⟩
  rw [liftTo,diff_std,first_move]
  simp only [Raised,show StdM.S i = i+1 from rfl,expr,compute_std,ofNat_encode,tinted,
    len_expr,raised_columns,List.length_map]
  refine ⟨twin_std l _,trivial,?_⟩
  intro j h
  rw [get_expr _ _ h,get_expr _ _ (by rw [raised_columns,List.length_map];exact h)]
  simp only [raised_columns,List.getElem_map]
  exact change_std l _

def bumps (u : N) := ∀ z ≤ u, let i := R.left z
  let t := R.left (R.right z)
  let x := R.right (R.right z)
  i ≤ t → Raised R i t x (liftTo R i t x)

theorem bumps_pr : Raw.PRPred (fun A z => bumps A z) := by
  have i := Raw.PR.id.right.left
  have t := Raw.PR.id.right.right.left
  have x := Raw.PR.id.right.right.right
  have y := (move_pr i.succ (diff_pr.comp (t.pair i)) x).left
  refine (((t.lt i).neg.imp (raised_pr i t x y)).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V B n
  simp only [bumps,liftTo,B.right_pair,B.s,B.M.lt_next_iff,not_lt]

def shift (m : ℕ) : R5WHistory.Extra m where
  check A := bumps A
  pr := bumps_pr
  std _ _ _ _ h := raised_std h _
end
end R5WRender
