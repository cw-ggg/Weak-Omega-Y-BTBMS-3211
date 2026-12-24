import StarSplit
import LetterBridge

/-! The outer donor in §3. All addresses are zero based, except for `Starts`,
`First`, `Frame.p` and literal constructors, which use Raw pointers. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight

structure Frame where
  b : Expr
  P : Column
  p : Nat

def Frame.put (f : Frame) (h : Expr) := f.b.snoc (f.P.snoc f.p h)

def Starts (x : Expr) (v : Nat) : Prop :=
  ∃ c cs h es, x.columns = c :: cs ∧ c.entries = (v,h) :: es

def First (c : Column) (v : Nat) : Prop :=
  ∃ h es, c.entries = (v,h) :: es ∧ Starts h (v+1)

def Shell (u : Nat) (s : Column) : Prop :=
  (∃ es, s.entries = (u+1,.nil) :: es) ∧ ∀ e ∈ s.entries, e.2 = .nil

def ctrl (u j : Nat) (s : Column) (z : Nat) := (pile u j).snoc (s.snoc (z+1) .nil)

def addr (u j : Nat) := u+1+j+1

def mark (u j : Nat) (s : Column) (z : Nat) : Focus := ⟨z+1,addr u j,s,1,false⟩

def Restored (u j : Nat) (s : Column) (z : Nat) (x : Expr) : Prop :=
  ∃ c cs h es, x.columns = (pile u j).columns ++ c :: cs ∧
    c.entries = s.entries ++ (z,h) :: es ∧ Starts h (addr u j)

variable {u j z r d : Nat} {s c : Column} {f : Frame} {x : Expr}

theorem Shell.ne (hs : Shell u s) : s ≠ .nil := by
  obtain ⟨es,e⟩ := hs.1
  rintro rfl
  contradiction

theorem Starts.ne (hx : Starts x r) : x ≠ .nil := by
  obtain ⟨_,_,_,_,eq,_⟩ := hx
  rintro rfl
  contradiction

theorem Starts.move (hx : Starts x r) (k n : Nat) : Starts (raise k n x) (bump k n r) := by
  obtain ⟨a,as,h,es,eq,e⟩ := hx
  refine ⟨raiseColumn k n a,as.map (raiseColumn k n),raise k n h, es.map (raised k n),?_,?_⟩
  · rw [raised_columns, eq, List.map_cons]
  · rw [raised_entries, e, List.map_cons]; rfl

theorem Starts.first (hx : Starts x r) (k n : Nat) :
    TBMS.Native.cmp (raise k n x) .nil = .gt := by
  obtain ⟨_,_,_,_,e,_⟩ := hx
  rw [TBMS.Native.cmp, expr_comparators, raised_columns, e]
  rfl

theorem retain_all (hs : Shell u s) (hc : First c z) (k d : Nat) :
    retain k d c.entries s.entries = c.entries := by
  obtain ⟨h,es,e,hh⟩ := hc
  rw [e]
  generalize eq : s.entries = l
  have ok : ∀ a ∈ l, a.2 = Expr.nil := eq ▸ hs.2
  clear eq
  induction l with
  | nil => rw [retain]
  | cons a l ih =>
    rw [retain]
    simp only [ok a List.mem_cons_self, hh.first k d]
    exact ih (fun e he => ok e (List.mem_cons_of_mem _ he))

theorem entries (l : List Entry) : (Column.ofEntries l).entries = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    unfold Column.ofEntries at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Column.entries, ih]

/-- Exact level-one splice for either self or earlier donors. -/
theorem fs_loop (len : f.b.columns.length = u) (hs : Shell u s) (hz : z ≤ u)
    (idx : (f.put (ctrl u j s z)).columns[z]? = some c)
    (ret : retain (z+1) (addr u j-(z+1)) c.entries s.entries = c.entries)
    {a : Expr} (aft : Expr.ofColumns ((f.put (ctrl u j s z)).columns.drop (z+1)) = a)
    (live : a ≠ .nil ∨ c.entries ≠ []) (n : Nat) :
    Raw.fs (f.put (ctrl u j s z)) n = some (f.put (Expr.ofColumns
      ((pile u j).columns ++ loop (mark u j s z) a c.entries 0 n))) := by
  let y := f.put (ctrl u j s z)
  have loc : locate (u+1) (ctrl u j s z) = some ⟨z+1,addr u j,s,0,false⟩ := by
    simp [ctrl, locate, hs.ne, addr]
  rw [Raw.fs, Frame.put, run, Nat.zero_add, len, loc]
  simp only [Bool.false_eq_true, false_and, false_or, if_false, if_neg (by omega : ¬u+1 < z+1)]
  change splice 0 y (mark u j s z) n = _
  have yl : y.columns.length = u+1 := by simp [y, Frame.put, Expr.columns, len]
  unfold splice
  rw [if_neg (by simp only [mark, addr, yl]; omega)]
  simp only [show (mark u j s z).root = z+1 from rfl, Nat.sub_zero, Nat.add_sub_cancel,
    show (mark u j s z).below = s from rfl, show (mark u j s z).tail = addr u j from rfl]
  unfold y
  rw [idx, Option.getD_some, ret, aft, if_neg (by tauto)]
  simp only [Frame.put, ctrl, show (mark u j s z).level = 1 from rfl, replace, fixed0,
    fixedCol, bump, Nat.add_zero, ite_self]

/-- The second block is nonempty even when the raised stack has length zero. -/
theorem second_starts (hs : Shell u s) (j : Nat) (l : List Entry) :
    Starts (Expr.ofColumns ((raise (u+1) (addr u j-(u+1)) (pile u j)).columns ++
      prepend (mark u j s u) .nil l 1 [])) (addr u j) := by
  have inc : bump (u+1) (addr u j-(u+1)) (u+1) = addr u j := by
    rw [bump, if_neg (lt_irrefl _)]; unfold addr; omega
  have e : (pile u j).columns = stack u j := TBMSY.Band.list_columns _
  rw [Starts, TBMSY.Band.list_columns, raised_columns, e]
  cases j with
  | zero =>
    obtain ⟨es,he⟩ := hs.1
    simp only [stack, List.replicate_zero, List.map_nil, List.nil_append, prepend, mark,
      if_true, Nat.one_mul, he, List.map_cons, List.cons_append]
    simp only [raised, inc, raise]
    exact ⟨_,[],.nil,_,rfl,entries _⟩
  | succ j =>
    rw [stack, List.replicate_succ, List.map_cons, List.cons_append]
    refine ⟨_,_,.nil,[(addr u (j+1),.nil)],rfl,?_⟩
    rw [raised_entries]; simp [two, bare, Column.entries, raised, inc, raise]

/-- The active head is the only donor head. The second block is plugged into
its height before the first block can be read. -/
theorem self_empty_exact (len : f.b.columns.length = u) (hs : Shell u s) (hp : f.P = .nil)
    (par : f.p = u) (j : Nat) :
    let fresh := prepend (mark u j s u) .nil [(u,ctrl u j s u)] 1 []
    let g := Expr.ofColumns ((raise (u+1) (addr u j-(u+1)) (pile u j)).columns ++ fresh)
    ∃ y, Raw.fs (f.put (ctrl u j s u)) 2 = some (f.put y) ∧
      y.columns = (pile u j).columns ++ [Column.ofEntries (s.entries ++ [(u,g)])] := by
  let h := ctrl u j s u
  let c := f.P.snoc f.p h
  let m := mark u j s u
  have idx : (f.put h).columns[u]? = some c := by
    rw [← len]
    exact List.getElem?_concat_length
  have aft : Expr.ofColumns ((f.put h).columns.drop (u+1)) = .nil := by
    rw [List.drop_eq_nil_of_le (by simp [Frame.put, Expr.columns, len])]; rfl
  have ce : c.entries = [(u,h)] := by rw [show c = f.P.snoc f.p h from rfl,hp,par]; rfl
  have hh : Starts h (u+1) := by
    obtain ⟨es,he⟩ := hs.1
    simp only [Starts, h, ctrl, Expr.columns, pile, TBMSY.Band.list_columns, stack]
    cases j with
    | zero => exact ⟨_,[],.nil,es ++ [(u+1,.nil)],rfl,by rw [Column.entries,he]; rfl⟩
    | succ j => rw [List.replicate_succ,List.cons_append]; exact ⟨_,_,.nil,[(u+1,.nil)],rfl,rfl⟩
  have hc : First c u := ⟨_,_,ce,hh⟩
  refine ⟨_,fs_loop len hs le_rfl idx (retain_all hs hc _ _) aft (.inr (by simp [ce])) 2,?_⟩
  let fresh := prepend m .nil [(u,h)] 1 []
  let g := Expr.ofColumns ((raise (u+1) (addr u j-(u+1)) (pile u j)).columns ++ fresh)
  have ins : insertHigh (u+1) (addr u j-(u+1)) 1 fresh [(u,h)] = [(u,g)] := by
    change [(u,replace (u+1) (addr u j-(u+1)) fresh 0 (ctrl u j s u))] = _
    rw [ctrl,replace]
  have first : prepend m .nil [(u,h)] 0 fresh = [Column.ofEntries (s.entries ++ [(u,g)])] := by
    simp only [prepend,m,mark,if_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul,ins,
      ← raised_entries,fixedCol]
  rw [TBMSY.Band.list_columns,ce,loop,loop,loop]
  exact congrArg ((pile u j).columns ++ ·) first

theorem self_empty (len : f.b.columns.length = u) (hs : Shell u s) (hp : f.P = .nil)
    (par : f.p = u) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s u)) 2 = some (f.put y) ∧ Restored u j s u y := by
  obtain ⟨y,step,e⟩ := self_empty_exact len hs hp par j
  exact ⟨y,step,_,[],_,[],e,entries _,second_starts hs j _⟩

theorem First.snoc (hc : First c z) (p : Nat) (x : Expr) : First (c.snoc p x) z := by
  obtain ⟨h,es,e,hh⟩ := hc
  exact ⟨h,es ++ [(p,x)],by rw [Column.entries,e]; rfl,hh⟩

theorem Starts.lift (hx : Starts x r) (hr : r ≤ d) : Starts (raise r (d-r) x) d := by
  have h := hx.move r (d-r)
  rwa [bump,if_neg (lt_irrefl _),Nat.add_sub_of_le hr] at h

theorem self_prefix (len : f.b.columns.length = u) (hs : Shell u s) (hp : First f.P u)
    (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s u)) 2 = some (f.put y) ∧ Restored u j s u y := by
  let h := ctrl u j s u
  let c := f.P.snoc f.p h
  have idx : (f.put h).columns[u]? = some c := by rw [← len]; exact List.getElem?_concat_length
  have aft : Expr.ofColumns ((f.put h).columns.drop (u+1)) = .nil := by
    rw [List.drop_eq_nil_of_le (by simp [Frame.put, Expr.columns, len])]; rfl
  have hc : First c u := hp.snoc _ _
  have live : c.entries ≠ [] := by simp [c,Column.entries]
  refine ⟨_,fs_loop len hs le_rfl idx (retain_all hs hc _ _) aft (.inr live) 2,?_⟩
  obtain ⟨g,es,e,hg⟩ := hp
  have hg' := hg.lift (d := addr u j) (by unfold addr; omega)
  unfold Restored
  rw [TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,if_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul,← raised_entries,fixedCol,
    insertHigh,listed,show c = f.P.snoc f.p h from rfl,e,List.map_cons,List.cons_append]
  exact ⟨_,[],_,_,rfl,entries _,hg'⟩

theorem self_two (len : f.b.columns.length = u) (hs : Shell u s)
    (hp : (f.P = .nil ∧ f.p = u) ∨ First f.P u) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s u)) 2 = some (f.put y) ∧ Restored u j s u y := by
  rcases hp with ⟨he,eq⟩ | hp
  · exact self_empty len hs he eq j
  · exact self_prefix len hs hp j

/-- If the donor lies strictly to the left, `after` is a snoc even when there
are no intermediate columns. -/
theorem outer_after (len : f.b.columns.length = u) (hz : z < u) (h : Expr) :
    Expr.ofColumns ((f.put h).columns.drop (z+1)) =
      (Expr.ofColumns (f.b.columns.drop (z+1))).snoc (f.P.snoc f.p h) := by
  rw [Frame.put, Expr.columns, List.drop_append_of_le_length (by omega), Expr.ofColumns,
    List.foldl_append]; rfl

theorem earlier_one (len : f.b.columns.length = u) (hs : Shell u s) (hz : z < u)
    (idx : f.b.columns[z]? = some c) (hc : First c z) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s z)) 1 = some (f.put y) ∧ Restored u j s z y := by
  let h := ctrl u j s z
  have ix : (f.put h).columns[z]? = some c := by
    rw [Frame.put,Expr.columns,List.getElem?_append_left (by omega),idx]
  refine ⟨_,fs_loop len hs hz.le ix (retain_all hs hc _ _) (outer_after len hz h)
    (.inl (by simp)) 1,?_⟩
  obtain ⟨g,es,e,hg⟩ := hc
  have hg' := hg.lift (d := addr u j) (by unfold addr; omega)
  unfold Restored
  rw [TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    ← raised_entries,fixedCol,e,List.map_cons]
  exact ⟨_,_,_,_,rfl,entries _,hg'⟩

#print axioms self_empty
#print axioms self_prefix
#print axioms self_two
#print axioms earlier_one
end R4Lower
