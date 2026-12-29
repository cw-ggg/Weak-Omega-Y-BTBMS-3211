import R5PointAnchorSeed
/-! 任意父号的裸头公开切割。中间复制体允许含任意附高。 -/
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview

noncomputable def Naked (c : Column) := ∀ e ∈ c.entries, e.2 = Expr.nil

theorem no_height (r d : ℕ) (s : List Entry) (e : ∀ a ∈ s, a.2 = Expr.nil) :
    s.map (fun x => (x.1,raise r d x.2)) = s := by
  conv => rhs; rw [← List.map_id s]
  apply List.map_congr_left
  intro x m
  change (_,_) = x
  rw [e x m,raise,← e x m]

theorem scan_naked (r d : ℕ) {s t : List Entry} (hs : ∀ a ∈ s, a.2 = Expr.nil)
    (ht : ∀ a ∈ t, a.2 = Expr.nil) : retain r d s t = s.drop t.length := by
  induction s generalizing t with
  | nil => rw [retain,List.drop_nil]
  | cons x xs ih =>
    cases t with
    | nil => rw [retain]; rfl
    | cons y ys =>
      rw [retain,hs x (by simp),ht y (by simp),raise,(cmp_eq_iff _ _).mpr rfl]
      exact ih (fun a m => hs a (by simp [m])) (fun a m => ht a (by simp [m]))

noncomputable def front (p d j : ℕ) (q c : Column) := Column.ofEntries
  ((raiseColumn (p+1) (j*d) q).entries ++ c.entries.drop q.entries.length)

noncomputable def pieceAt (p d j : ℕ) (q c : Column) (cs : List Column) :=
  front p d j q c :: cs.map (raiseColumn (p+1) ((j+1)*d))

noncomputable def splitAt (p d : ℕ) (q : Column) : Focus := ⟨p+1,p+1+d,q,0,false⟩

theorem bare_loop (p d : ℕ) (q c : Column) (hc : Naked c) (cs : List Column) (j n : ℕ) :
    loop (splitAt p d q) ((Expr.ofColumns cs).snoc (q.snoc (p+1) .nil))
      (c.entries.drop q.entries.length) j n =
    (List.range' j n).flatMap (fun i => pieceAt p d i q c cs) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,List.range'_succ,List.flatMap_cons]
    have t := no_height (p+1) ((j+1)*d) (c.entries.drop q.entries.length)
      (fun x m => hc x (List.mem_of_mem_drop m))
    simp [prepend,splitAt,t,pieceAt,front,replace,raised_entries,raised_columns,TBMSY.Band.list_columns]

theorem public_cut {b : Expr} {p : ℕ} {q c : Column} (hc : Naked c) (hq : Naked q)
    (r : b.columns[p]? = some c) (n : ℕ) :
    Raw.fs (b.snoc (q.snoc (p+1) .nil)) n = some (Expr.ofColumns (b.columns ++
      (List.range n).flatMap fun j => pieceAt p (b.columns.length-p) j q c (b.columns.drop (p+1)))) := by
  have l := (List.getElem?_eq_some_iff.mp r).1
  let a := q.snoc (p+1) .nil
  let d := b.columns.length-p
  have t : b.columns.length+1 = p+1+d := by omega
  have src : Expr.ofColumns ((b.snoc a).columns.drop (p+1)) =
      (Expr.ofColumns (b.columns.drop (p+1))).snoc a := by
    apply Scope.cols_inj
    rw [TBMSY.Band.list_columns,Expr.columns,List.drop_append_of_le_length l,Expr.columns,
      TBMSY.Band.list_columns]
  have ls : ((b.snoc a).columns[p]?).getD .nil = c := by
    rw [Expr.columns,List.getElem?_append_left l,r]; rfl
  rw [Raw.fs,run,Nat.zero_add,locate,t]
  change splice 0 (b.snoc a) (splitAt p d q) n = _
  have good : ¬(p+1 ≤ 0 ∨ 0+(b.snoc a).columns.length < p+1 ∨ p+1+d ≤ p+1) := by
    rw [Expr.columns,List.length_append]; omega
  simp only [splice,splitAt,good,ite_false,Nat.sub_zero,Nat.add_sub_cancel,ls,src,
    Nat.add_sub_cancel_left,scan_naked _ _ hc hq]
  rw [if_neg (by simp),replace,fixed0,List.range_eq_range']
  exact congrArg (fun z => some (Expr.ofColumns (b.columns ++ z)))
    (bare_loop p d q c hc (b.columns.drop (p+1)) 0 n)

theorem public_child {x : Cut} {b : Expr} {p : ℕ} {q c : Column}
    (e : code x = b.snoc (q.snoc (p+1) .nil)) (hc : Naked c) (hq : Naked q)
    (r : b.columns[p]? = some c) (n : ℕ) : (code (child x n)).columns = b.columns ++
      (List.range n).flatMap fun j => pieceAt p (b.columns.length-p) j q c (b.columns.drop (p+1)) := by
  have t := public_cut hc hq r n
  rw [← e] at t
  rw [next_code t,TBMSY.Band.list_columns]

theorem front_entries {q : Column} (hq : Naked q) (p d j : ℕ) (c : Column) :
    (front p d j q c).entries = (q.entries.map fun e => (bump (p+1) (j*d) e.1,Expr.nil)) ++
      c.entries.drop q.entries.length := by
  rw [front,TBMS.Geometry.entries_of_list,raised_entries]
  congr 1
  apply List.map_congr_left; intro x m; rw [raised,hq x m,raise]
end R5PointAnchor
