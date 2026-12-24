import R4LowerClip

/-! When the control is zero all copied heads at the next column point
back to the newly written shell. A nonempty query consumes at least its
first bare head. Every surviving parent precedes the outer host. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Prefix (Ctx Path generated)
open R4Prefix.Ctx (Below)

variable {u j r : Nat} {f : Frame} {s q : Column} {src h x : Expr}

structure FinalShell (u : Nat) (s : Column) : Prop where
  toShell : Shell u s
  small : ∃ es, s.entries = (u+1,.nil) :: es ∧ Below (u+1) es

private theorem reduced (hs : FinalShell u s) (nq : q ≠ .nil) (a : Nat) :
    Below (u+1) (retain a (a+1-a) s.entries q.entries) := by
  obtain ⟨es,e,bd⟩ := hs.small
  have ne : q.entries ≠ [] := by intro h; exact nq (column_eq h)
  rw [e]
  cases he : q.entries with
  | nil => contradiction
  | cons p l =>
    have le : TBMS.Native.cmp .nil p.2 ≠ .gt := by
      rw [TBMS.Native.cmp,expr_comparators]; cases p.2.columns <;> simp [Expr.columns,lexRun]
    rw [retain,raise]
    cases eq : TBMS.Native.cmp .nil p.2 with
    | gt => contradiction
    | lt => exact fun v hv => bd v ((Raw.Scope.retained ..).subset hv)
    | eq => exact fun v hv => bd v ((Raw.Scope.retained ..).subset hv)

theorem same_erase (len : f.b.columns.length = u) (hs : FinalShell u s) (nq : q ≠ .nil)
    (g : Generated (f.put (((pile u j).snoc s).snoc (q.snoc (addr u j) .nil)))) :
    Path (f.put (((pile u j).snoc s).snoc q))
      (f.put (((pile u j).snoc s).snoc (q.snoc (addr u j) .nil))) := by
  let a := addr u j
  let l := retain a (a+1-a) s.entries q.entries
  let es := l.map (fun e => (e.1,raise a (a+1-a) e.2))
  let c := Column.ofEntries (q.entries ++ es)
  let b := (pile u j).snoc s
  have step : Raw.Step (f.put (b.snoc c)) (f.put (b.snoc (q.snoc a .nil))) :=
    ⟨by simp [Frame.put],1,same_query len q j s⟩
  have bd : Below (f.b.columns.length+1) es := by
    rw [len]
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact reduced hs nq a v hv
  exact (R4Prefix.inner_below (d:=c) (generated g (.single step)) nq (entries _) bd).tail step

/-- Discard a sequence of lifted outer-column-one entries, each pointing
back to the newly written column. -/
theorem same_trim (len : f.b.columns.length = u) (hs : FinalShell u s) {c : Column}
    {es : List Entry} (eq : c.entries = (addr u j,h) :: es) (bd : ∀ e ∈ es, e.1 = addr u j)
    (g : Generated (f.put (((pile u j).snoc s).snoc c))) :
    Path (f.put (((pile u j).snoc s).snoc (bare (addr u j))))
      (f.put (((pile u j).snoc s).snoc c)) := by
  let a := addr u j
  let b := (pile u j).snoc s
  let C := Ctx.root.push f.b f.P f.p
  induction es using List.reverseRecOn generalizing c with
  | nil =>
    have ec : c = Column.snoc .nil a h := column_eq eq
    subst c
    exact (C.push b .nil a).columns (x:=h) (y:=.nil) g List.nil_prefix
  | append_singleton es v ih =>
    let q := Column.ofEntries ((a,h)::es)
    have e : q.entries = (a,h)::es := entries _
    have ne : q ≠ .nil := by intro emp; rw [emp] at e; contradiction
    have ec : c = q.snoc a v.2 := column_eq (by
      rw [eq,Column.entries,e,show (a,v.2) = v from Prod.ext (bd v (by simp)).symm rfl]; rfl)
    subst c
    have bare := (C.push b q a).columns (x:=v.2) (y:=.nil) g List.nil_prefix
    have drop := (same_erase len hs ne (j:=j) (generated g bare)).trans bare
    exact (ih e (fun w hw => bd w (List.mem_append_left _ hw)) (generated g drop)).trans drop

/-- All parents in outer column one equal one. -/
theorem parents_one {w : List Letter} (rd : WeakE.Cover.Reads 1 s w) :
    ∀ e ∈ s.entries, e.1 = 1 := by
  induction rd with
  | nil => simp [Column.entries]
  | add _ hp _ _ ih =>
    intro e he
    rw [Column.entries,List.mem_append,List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih _ he
    · simp only; omega

def AtHead (x : Expr) (n : Nat) :=
  ∀ c cs, x.columns = c :: cs → ∀ e ∈ c.entries, e.1 = n

theorem at_one (a : Base f u) (h : Expr) :
    AtHead ((Expr.ofColumns (f.b.columns.drop 1)).snoc (f.P.snoc f.p h)) 1 := by
  intro c cs eq
  rw [Expr.columns,TBMSY.Band.list_columns] at eq
  rcases (Nat.succ_le_of_lt a.pos).eq_or_lt with e | lt
  · change 1 = u at e
    subst u
    rw [List.drop_eq_nil_of_le a.len.le,List.nil_append,List.cons.injEq] at eq
    rw [← eq.1,Column.entries]
    intro v hv
    rcases List.mem_append.mp hv with hp|hp
    · obtain ⟨_,rd⟩ := a.read; exact parents_one rd _ hp
    · obtain rfl := List.mem_singleton.mp hp
      have := a.parent
      have := a.positive
      simp only; omega
  · obtain ⟨d,idx,_⟩ := a.early 1 (by decide) lt
    obtain ⟨l,ed⟩ := List.getElem?_eq_some_iff.mp idx
    rw [List.drop_eq_getElem_cons l,ed,List.cons_append,List.cons.injEq] at eq
    obtain ⟨_,rd⟩ := (a.prior _ _ idx).1
    rw [← eq.1]; exact parents_one rd

theorem AtHead.replace {b : Expr} {p k d : Nat} {c : Column}
    (a : AtHead (b.snoc (c.snoc p h)) r) (fresh : List Column) :
    AtHead (Raw.replace k d fresh 1 (b.snoc (c.snoc p h))) (bump k d r) := by
  intro q qs eq
  rw [Raw.replace,Expr.columns,raised_columns] at eq
  cases e : b.columns with
  | nil =>
    rw [e,List.map_nil,List.nil_append,List.cons.injEq] at eq
    rw [← eq.1,Column.entries,raised_entries]
    have t := a (c.snoc p h) [] (by rw [Expr.columns,e]; rfl)
    rw [Column.entries] at t
    intro v hv
    rcases List.mem_append.mp hv with hp|hp
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
      exact congrArg (bump k d) (t w (List.mem_append_left _ hw))
    · obtain rfl := List.mem_singleton.mp hp
      exact congrArg (bump k d) (t (p,h) (by simp))
  | cons z zs =>
    rw [e,List.map_cons,List.cons_append,List.cons.injEq] at eq
    rw [← eq.1,raised_entries]
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact congrArg (bump k d) (a z (zs ++ [c.snoc p h]) (by rw [Expr.columns,e]; rfl) w hw)

theorem direct_zero (g : Generated src) (a : Base f u) (hs : FinalShell u s)
    (hx : f.Reach src (ctrl u j s 0)) :
    f.Reach src (((pile u j).snoc s).snoc (bare (addr u j))) := by
  let h := ctrl u j s 0
  let after := (Expr.ofColumns (f.b.columns.drop 1)).snoc (f.P.snoc f.p h)
  have ix : (f.put h).columns[0]? = some Column.nil := by
    rw [Frame.put,Expr.columns,List.getElem?_append_left (by rw [a.len]; exact a.pos),a.zero]
  have ret : retain (0+1) (addr u j-(0+1)) Column.nil.entries s.entries = [] := by
    rw [Column.entries,retain]
  have step := fs_loop a.len hs.toShell a.pos.le ix ret (outer_after a.len a.pos h) (.inl (by simp)) 2
  let fresh := loop (mark u j s 0) after [] 1 1
  have hw := replace_first (next_starts a.toDonors h) 1 (addr u j-1) fresh
  have all := (at_one a h).replace (k:=1) (d:=addr u j-1) fresh
  rw [bump,if_neg (lt_irrefl _),Nat.add_sub_of_le (by unfold addr; omega)] at hw all
  obtain ⟨c,cs,t,es,ec,et⟩ := hw
  have eq : (Expr.ofColumns ((pile u j).columns ++ loop (mark u j s 0) after [] 0 2)).columns =
      ((pile u j).snoc s).columns ++ c :: cs := by
    rw [← ec,TBMSY.Band.list_columns,loop]
    simp only [prepend,mark,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
      ← raised_entries,fixedCol,List.map_nil,List.append_nil,listed,
      Expr.columns,List.append_assoc,List.singleton_append]
    rfl
  have bd : ∀ e ∈ es, e.1 = addr u j := fun v hv => all c cs ec v (by rw [et]; simp [hv])
  have hy := hx.next step
  have gy := generated g hy
  have cut := R4Prefix.height (y:=((pile u j).snoc s).snoc c) (b:=f.b) (c:=f.P) (p:=f.p)
    gy ⟨cs,by rw [Expr.columns,List.append_assoc,List.singleton_append]; exact eq.symm⟩
  exact (same_trim a.len hs et bd (generated gy cut)).trans (cut.trans hy)

#print axioms same_erase
#print axioms same_trim
#print axioms direct_zero
end R4Lower
