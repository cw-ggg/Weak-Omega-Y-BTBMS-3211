import R5PointAnchorMove
set_option autoImplicit false
namespace R5PointAnchor.Move
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable (u : Move)

noncomputable def focus (p : Focus) : Focus := ⟨p.root+u.d,p.tail+u.d,u.cells p.below,p.level,p.special⟩

theorem repl (r m k : ℕ) (f : List Column) (x : Expr) :
    replace (r+u.d) m (f.map u.column) k (u.word x) = u.word (replace r m f k x) := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | snoc x c => rw [word,replace,replace,shift,cols,listedWord,List.map_append]
  | succ k ih =>
    cases x with
    | nil => rfl
    | snoc x c =>
      cases c with
      | nil =>
        rw [word,column,replace,word,column]
        rcases u.ok with e|⟨p,l,e⟩
        · rw [e,replace,shift]
        · simp [e,replace,shift,raiseColumn,bump,show p < r+u.d by omega]
      | snoc c v h => rw [word,column,replace,replace,word,column,shift,shiftCells,bump_eq,ih]

theorem scan (r m : ℕ) (a b : List Entry) :
    retain (r+u.d) m (a.map u.cell) (b.map u.cell) = (retain r m a b).map u.cell := by
  induction a,b using retain.induct r m with
  | case1 => simp [retain]
  | case2 => simp [retain]
  | case3 | case4 | case5 =>
    rw [List.map_cons,List.map_cons,retain,retain]
    simp_all only [cell,shift,cmp_word,List.map_cons]

theorem insert (r m k : ℕ) (f : List Column) (a : List Entry) :
    insertHigh (r+u.d) m k (f.map u.column) (a.map u.cell) =
      (insertHigh r m k f a).map u.cell := by
  unfold insertHigh
  rw [← listedCells]
  cases Column.ofEntries a with
  | nil => rfl
  | snoc c v h =>
    simp only [cells,ents,List.map_append,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,cell,shift,repl]
private theorem make (a : List Entry) (h : a ≠ []) :
    u.column (.ofEntries a) = .ofEntries (a.map u.cell) := by
  rw [← listedCells]
  cases e : Column.ofEntries a with
  | snoc => rfl
  | nil => exact (h ((TBMS.Geometry.entries_of_list a).symm.trans (by rw [e]; rfl))).elim

private theorem insert_ne (r m k : ℕ) (f : List Column) (a : List Entry) (h : a ≠ []) :
    insertHigh r m k f a ≠ [] := by
  unfold insertHigh
  cases e : Column.ofEntries a with
  | snoc => simp
  | nil => exact (h ((TBMS.Geometry.entries_of_list a).symm.trans (by rw [e]; rfl))).elim

private theorem regular (p : Focus) (x : Expr) (s : List Entry) (j : ℕ) (f : List Column)
    (h : p.below.entries ≠ [] ∨ s ≠ []) (own : x ≠ .nil ∨ s ≠ []) :
    prepend (u.focus p) (u.word x) (s.map u.cell) j (f.map u.column) =
      (prepend p x s j f).map u.column := by
  have low (m : ℕ) : (u.cells p.below).entries.map (raised (p.root+u.d) m) =
      (p.below.entries.map (raised p.root m)).map u.cell := by
    rw [← raised_entries,shiftCells,ents,raised_entries]
  have high (m : ℕ) : (s.map u.cell).map (fun a => (a.1,raise (p.root+u.d) m a.2)) =
      (s.map (fun a => (a.1,raise p.root m a.2))).map u.cell := by
    simp only [List.map_map,Function.comp_def,cell,shift]
  simp only [prepend,focus,word_nil,Nat.add_sub_add_right,low,high,insert,repl,cols]
  split
  · rename_i e
    rw [List.map_cons,List.map_nil,make _ _ (by
      intro g; exact insert_ne _ _ _ _ _ (own.resolve_left (by simp [e])) (List.append_eq_nil_iff.mp g).2),List.map_append]
  · rw [List.map_cons,make _ _ (by simp; tauto),List.map_append]

noncomputable def donor (p : Focus) (c : Column) := retain p.root (p.tail-p.root) c.entries p.below.entries

theorem scan_donor (p : Focus) (c : Column) :
    donor (u.focus p) (u.column c) =
      if c = .nil ∧ p.below.entries = [] then u.z.entries else (donor p c).map u.cell := by
  simp only [donor,focus,Nat.add_sub_add_right,ents]
  cases c with
  | snoc c v h =>
    rw [show u.column (.snoc c v h) = u.cells (.snoc c v h) by rfl,ents,scan,if_neg (by simp)]
  | nil =>
    rw [column,Column.entries,retain]
    cases p.below.entries with
    | nil => cases u.z.entries <;> simp [retain]
    | cons x xs =>
      rcases u.ok with e|⟨q,_,e⟩
      · simp [e,Column.entries,retain]
      · simp only [e,Column.entries,List.nil_append,List.map_cons,retain,raise]
        simp [cell,TBMS.Native.cmp,Expr.comparators]; cases (u.word x.2).columns <;> rfl

theorem donor_ne {p : Focus} {c : Column} (h : donor p c ≠ []) :
    donor (u.focus p) (u.column c) ≠ [] := by
  rw [scan_donor,if_neg (by rintro ⟨rfl,_⟩; simp [donor,Column.entries,retain] at h)]
  simpa using h

theorem loops (p : Focus) (x : Expr) (c : Column) (j n : ℕ)
    (guard : 0 < n → x ≠ .nil ∨ donor p c ≠ []) :
    loop (u.focus p) (u.word x) (donor (u.focus p) (u.column c)) j n =
      (loop p x (donor p c) j n).map u.column := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have own := guard (Nat.succ_pos _)
    rw [loop,loop,ih _ (fun _ => own),scan_donor]
    split
    · rename_i e
      obtain ⟨rfl,empty⟩ := e
      have no : donor p .nil = [] := by rw [donor,Column.entries,retain]
      have ne := own.resolve_right (by simp [no])
      have zz (r m : ℕ) : u.z.entries.map (fun a => (a.1,raise r m a.2)) = u.z.entries := by
        rcases u.ok with a|⟨_,_,a⟩ <;> rw [a] <;> rfl
      simp only [prepend,word_nil,if_neg ne,no,focus,Nat.add_sub_add_right,ents,empty,
        List.map_nil,List.nil_append,zz,listed,repl,cols,List.map_cons]
      rfl
    · rename_i e
      apply regular _ _ _ _ _ _ _ own
      by_cases l : p.below.entries = []
      · right
        have t : c ≠ .nil := fun b => e ⟨b,l⟩
        unfold donor
        rw [l]
        have pos : c.entries ≠ [] := fun m => t (column_eq m)
        cases k : c.entries with
        | nil => contradiction
        | cons => rw [retain]; simp
      · exact Or.inl l
end R5PointAnchor.Move
