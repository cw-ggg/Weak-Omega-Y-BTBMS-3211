import R4Lower

/-! The zero donor, same-level copy, and sentinel duplication. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight

variable {u j z r d : Nat} {s c : Column} {f : Frame} {x : Expr}

structure Donors (f : Frame) (u : Nat) : Prop where
  len : f.b.columns.length = u
  pos : 0 < u
  zero : f.b.columns[0]? = some Column.nil
  early : ∀ i, 0 < i → i < u → ∃ c, f.b.columns[i]? = some c ∧ First c i
  last : (f.P = .nil ∧ f.p = u) ∨ First f.P u

theorem lower (a : Donors f u) (hs : Shell u s) (hz : 0 < z) (hu : z ≤ u) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s z)) (if z = u then 2 else 1) = some (f.put y) ∧
      Restored u j s z y := by
  rcases hu.eq_or_lt with rfl | lt
  · rw [if_pos rfl]; exact self_two a.len hs a.last j
  · obtain ⟨c,idx,hc⟩ := a.early z hz lt
    rw [if_neg lt.ne]; exact earlier_one a.len hs lt idx hc j

theorem next_starts (a : Donors f u) (h : Expr) :
    Starts ((Expr.ofColumns (f.b.columns.drop 1)).snoc (f.P.snoc f.p h)) 1 := by
  rw [Starts,Expr.columns,TBMSY.Band.list_columns]
  rcases (Nat.succ_le_of_lt a.pos).eq_or_lt with eq | lt
  · have e : f.b.columns.length = 1 := a.len.trans eq.symm
    rw [List.drop_eq_nil_of_le e.le,List.nil_append]
    rcases a.last with ⟨hp,par⟩ | hp
    · rw [hp,par,← eq]; exact ⟨_,[],h,[],rfl,rfl⟩
    · obtain ⟨g,es,he,_⟩ := hp.snoc f.p h
      exact ⟨_,[],g,es,rfl,by rw [he,← eq]⟩
  · obtain ⟨c,idx,g,es,e,_⟩ := a.early 1 (by decide) lt
    obtain ⟨l,eq⟩ := List.getElem?_eq_some_iff.mp idx
    rw [List.drop_eq_getElem_cons l,eq,List.cons_append]
    exact ⟨_,_,g,es,rfl,e⟩

/-- At depth one the last slot's height can change, its parent cannot. -/
theorem replace_first {b : Expr} {p : Nat} (hx : Starts (b.snoc (c.snoc p x)) r)
    (k n : Nat) (fresh : List Column) :
    Starts (replace k n fresh 1 (b.snoc (c.snoc p x))) (bump k n r) := by
  obtain ⟨a,as,h,es,eq,e⟩ := hx
  rw [Expr.columns] at eq
  rw [Starts,replace,Expr.columns,raised_columns]
  cases he : b.columns with
  | cons d ds =>
    rw [he,List.cons_append,List.cons.injEq] at eq
    rw [eq.1,List.map_cons,List.cons_append]
    refine ⟨_,_,raise k n h,es.map (raised k n),rfl,?_⟩
    rw [raised_entries,e,List.map_cons]; rfl
  | nil =>
    rw [he,List.nil_append,List.cons.injEq] at eq
    rw [← eq.1,Column.entries] at e
    rw [List.map_nil,List.nil_append]
    cases ec : c.entries with
    | nil =>
      rw [ec,List.nil_append,List.cons.injEq,Prod.mk.injEq] at e
      refine ⟨_,[],replace k n fresh 0 x,[],rfl,?_⟩
      rw [Column.entries,raised_entries,ec,e.1.1]; rfl
    | cons v vs =>
      rw [ec,List.cons_append,List.cons.injEq] at e
      refine ⟨_,[],raise k n h,vs.map (raised k n) ++ [(bump k n p,replace k n fresh 0 x)],rfl,?_⟩
      rw [Column.entries,raised_entries,ec,e.1]; rfl

def ZeroOut (u j : Nat) (s : Column) (y : Expr) : Prop :=
  ∃ w, y.columns = ((pile u j).snoc s).columns ++ w.columns ∧ Starts w (addr u j)

/-- The empty donor leaves the shell intact. The next column starts with the
shifted pointer `addr u j`, including when `u = 1`. -/
theorem zero_two (a : Donors f u) (hs : Shell u s) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s 0)) 2 = some (f.put y) ∧ ZeroOut u j s y := by
  let h := ctrl u j s 0
  let after := (Expr.ofColumns (f.b.columns.drop 1)).snoc (f.P.snoc f.p h)
  have ix : (f.put h).columns[0]? = some Column.nil := by
    rw [Frame.put,Expr.columns,List.getElem?_append_left (by rw [a.len]; exact a.pos),a.zero]
  have ret : retain (0+1) (addr u j-(0+1)) Column.nil.entries s.entries = [] := by
    rw [Column.entries,retain]
  refine ⟨_,fs_loop a.len hs a.pos.le ix ret (outer_after a.len a.pos h) (.inl (by simp)) 2,?_⟩
  let fresh := loop (mark u j s 0) after [] 1 1
  have hw := replace_first (next_starts a h) 1 (addr u j-1) fresh
  rw [bump,if_neg (lt_irrefl _),Nat.add_sub_of_le (by unfold addr; omega)] at hw
  refine ⟨_,?_,hw⟩
  rw [TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    ← raised_entries,fixedCol,Column.entries,List.map_nil,List.append_nil,listed,
    Expr.columns,List.append_assoc,List.singleton_append]
  rfl

/-- The immediately preceding inner column is a same-layer donor, even with
an empty query. Direct parents of all surviving entries stay fixed. -/
theorem same_query (len : f.b.columns.length = u) (q : Column) (j : Nat) (s : Column) :
    let a := addr u j
    let l := retain a (a+1-a) s.entries q.entries
    let c := Column.ofEntries (q.entries ++ l.map (fun e => (e.1,raise a (a+1-a) e.2)))
    Raw.fs (f.put (((pile u j).snoc s).snoc (q.snoc (addr u j) .nil))) 1 =
      some (f.put (((pile u j).snoc s).snoc c)) := by
  intro a l c
  let y := ((pile u j).snoc s).snoc (q.snoc a .nil)
  let m : Focus := ⟨a,a+1,q,0,false⟩
  have lt : u+1 < a := by unfold a addr; omega
  have loc : locate (u+1) y = some m := by
    simp [y,locate,Expr.columns,m,a,addr,Nat.add_assoc]
  have idx : y.columns[a-(u+1)-1]? = some s := by
    rw [show a-(u+1)-1 = j by unfold a addr; omega]
    simp only [y,Expr.columns]
    rw [List.getElem?_append_left (by simp)]
    simpa only [pile_length] using (List.getElem?_concat_length (l:=(pile u j).columns) (a:=s))
  have aft : Expr.ofColumns (y.columns.drop (a-(u+1))) = .snoc .nil (q.snoc a .nil) := by
    rw [show a-(u+1) = ((pile u j).snoc s).columns.length by
      simp [Expr.columns,a,addr]; omega,
      show y.columns = ((pile u j).snoc s).columns ++ [q.snoc a .nil] from rfl,List.drop_left]; rfl
  have runy : run (u+1) y 1 = some (((pile u j).snoc s).snoc c) := by
    rw [show y = ((pile u j).snoc s).snoc (q.snoc a .nil) from rfl,run,locate,
      show u+1+((pile u j).snoc s).columns.length = a by simp [a,addr,Expr.columns]; omega]
    change splice (u+1) y m 1 = _
    unfold splice
    rw [if_neg (by simp [m,y,Expr.columns]; unfold a addr at *; omega)]
    simp only [m,idx,Option.getD_some,aft,reduceCtorEq,false_and,
      and_false,if_false,loop,prepend,← raised_entries,fixedCol,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
      replace,raise,Expr.columns,List.append_nil]
    change some (replace 0 0 [c] 0 (((pile u j).snoc s).snoc (q.snoc a .nil))) = _
    rw [replace,fixed0]; exact congrArg some (Trim.recover (((pile u j).snoc s).snoc c))
  change Raw.fs (f.put y) 1 = _
  rw [Raw.fs,Frame.put,run,Nat.zero_add,len,loc]
  simp only [m,Bool.false_eq_true,false_and,false_or,lt,if_true,if_false,runy,Option.map_some]
  rfl

/-- Querying the preceding column in the same layer copies the whole bare shell. -/
theorem same_one (len : f.b.columns.length = u) (hs : Shell u s) (j : Nat) :
    Raw.fs (f.put (((pile u j).snoc s).snoc (bare (addr u j)))) 1 =
      some (f.put (((pile u j).snoc s).snoc s)) := by
  let a := addr u j
  have ret : retain a (a+1-a) s.entries [] = s.entries := by
    cases s.entries <;> rw [retain]
  have high : s.entries.map (fun e => (e.1,raise a (a+1-a) e.2)) = s.entries := by
    apply List.map_congr_left (g:=id) _ |>.trans (List.map_id _)
    intro e he
    exact Prod.ext rfl (by change raise _ _ e.2 = e.2; rw [hs.2 e he,raise])
  have step := same_query len .nil j s
  simp only [Column.entries,List.nil_append,show addr u j = a from rfl,ret,high,listed] at step
  exact step

/-- A special step one layer deeper duplicates the restored head. -/
theorem sentinel (len : f.b.columns.length = u) (j v : Nat) :
    Raw.fs (f.put ((pile u j).snoc ((bare (u+1)).snoc (v+1)
      (.snoc .nil (bare (addr u j)))))) 2 = some (f.put (ctrl u j (two (u+1) (v+1)) v)) := by
  rw [Raw.fs,Frame.put,run,Nat.zero_add,len]
  simp [locate,addr,run,above,bare,dropLast,TBMS.Floor.refine,Frame.put,ctrl,two]

#print axioms lower
#print axioms zero_two
#print axioms same_one
#print axioms sentinel
end R4Lower
