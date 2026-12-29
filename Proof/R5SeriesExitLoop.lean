import R5SeriesExit
set_option autoImplicit false
namespace R5Series.Exit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable (u : Exit)

noncomputable def focus (p : Focus) : Focus := ⟨p.root+u.d,p.tail+u.d,u.cells p.below,p.level,p.special⟩

theorem repl {r : ℕ} (pr : 0 < r) (m k : ℕ) (f : List Column) (x : Expr) :
    replace (r+u.d) m (f.map u.column) k (u.word x) = u.word (replace r m f k x) := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | snoc x c => rw [word,replace,replace,shift _ pr,cols,listedWord,List.map_append]
  | succ k ih =>
    cases x with
    | nil => rfl
    | snoc x c =>
      cases c with
      | nil =>
        rw [word,column,replace,word,column]
        simp [z,R5PointAnchor.bare,replace,shift _ pr,raiseColumn,bump,show u.d < r+u.d by omega]
      | snoc c v h => rw [word,column,replace,replace,word,column,shift _ pr,shiftCells _ pr,bump_eq,ih]

theorem scan (r m : ℕ) (a b : List Entry) (ha : Clean a) (hb : Clean b) :
    retain (r+u.d) m (a.map u.cell) (b.map u.cell) = (retain r m a b).map u.cell := by
  induction a,b using retain.induct r m with
  | case1 => simp [retain]
  | case2 => simp [retain]
  | case3 | case4 | case5 =>
    obtain ⟨x,t⟩ := clean_cons.mp ha
    obtain ⟨y,v⟩ := clean_cons.mp hb
    rw [List.map_cons,List.map_cons,retain,retain]
    let d := R5PointAnchor.free u.d
    have h := d.shift r m
    change ∀ z, raise (r+u.d) m (d.word z) = d.word (raise r m z) at h
    simp only [cell,u.inside x,u.inside y,← show d = R5PointAnchor.free u.d from rfl,h,d.cmp_word]
    simp_all only [clean_cons,List.map_cons,cell,u.inside x,u.inside y,d]

theorem insert {r : ℕ} (pr : 0 < r) (m k : ℕ) (f : List Column) (a : List Entry) :
    insertHigh (r+u.d) m k (f.map u.column) (a.map u.cell) =
      (insertHigh r m k f a).map u.cell := by
  unfold insertHigh
  rw [← listedCells]
  cases Column.ofEntries a with
  | nil => rfl
  | snoc c v h =>
    simp only [cells,ents,List.map_append,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,cell,shift _ pr,repl _ pr]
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
    (pr : 0 < p.root) (h : p.below.entries ≠ [] ∨ s ≠ []) (own : x ≠ .nil ∨ s ≠ []) :
    prepend (u.focus p) (u.word x) (s.map u.cell) j (f.map u.column) =
      (prepend p x s j f).map u.column := by
  have low (m : ℕ) : (u.cells p.below).entries.map (raised (p.root+u.d) m) =
      (p.below.entries.map (raised p.root m)).map u.cell := by
    rw [← raised_entries,shiftCells _ pr,ents,raised_entries]
  have high (m : ℕ) : (s.map u.cell).map (fun a => (a.1,raise (p.root+u.d) m a.2)) =
      (s.map (fun a => (a.1,raise p.root m a.2))).map u.cell := by
    simp only [List.map_map,Function.comp_def,cell,shift _ pr]
  simp only [prepend,focus,word_nil,Nat.add_sub_add_right,low,high,insert _ pr,repl _ pr,cols]
  split
  · rename_i e
    rw [List.map_cons,List.map_nil,make _ _ (by
      intro g; exact insert_ne _ _ _ _ _ (own.resolve_left (by simp [e])) (List.append_eq_nil_iff.mp g).2),List.map_append]
  · rw [List.map_cons,make _ _ (by simp; tauto),List.map_append]

noncomputable def donor (p : Focus) (c : Column) := retain p.root (p.tail-p.root) c.entries p.below.entries

theorem scan_donor (p : Focus) (c : Column) (ca : Clean c.entries) (cb : Clean p.below.entries) :
    donor (u.focus p) (u.column c) =
      if c = .nil ∧ p.below.entries = [] then u.z.entries else (donor p c).map u.cell := by
  simp only [donor,focus,Nat.add_sub_add_right,ents]
  cases c with
  | snoc c v h =>
    rw [show u.column (.snoc c v h) = u.cells (.snoc c v h) by rfl,ents,scan _ _ _ _ _ ca cb,if_neg (by simp)]
  | nil =>
    rw [column,Column.entries,retain]
    cases p.below.entries with
    | nil => cases u.z.entries <;> simp [retain]
    | cons x xs =>
      simp only [z,R5PointAnchor.bare,Column.entries,List.nil_append,List.map_cons,retain,raise]
      simp [cell,TBMS.Native.cmp,Expr.comparators]; cases (u.word x.2).columns <;> rfl

theorem donor_ne {p : Focus} {c : Column} (ca : Clean c.entries) (cb : Clean p.below.entries) (h : donor p c ≠ []) :
    donor (u.focus p) (u.column c) ≠ [] := by
  rw [scan_donor _ _ _ ca cb,if_neg (by rintro ⟨rfl,_⟩; simp [donor,Column.entries,retain] at h)]
  simpa using h

theorem loops (p : Focus) (x : Expr) (c : Column) (j n : ℕ)
    (pr : 0 < p.root) (ca : Clean c.entries) (cb : Clean p.below.entries)
    (guard : 0 < n → x ≠ .nil ∨ donor p c ≠ []) :
    loop (u.focus p) (u.word x) (donor (u.focus p) (u.column c)) j n =
      (loop p x (donor p c) j n).map u.column := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have own := guard (Nat.succ_pos _)
    rw [loop,loop,ih _ (fun _ => own),scan_donor _ _ _ ca cb]
    split
    · rename_i e
      obtain ⟨rfl,empty⟩ := e
      have no : donor p .nil = [] := by rw [donor,Column.entries,retain]
      have ne := own.resolve_right (by simp [no])
      have zz (r m : ℕ) : u.z.entries.map (fun a => (a.1,raise r m a.2)) = u.z.entries := by
        rfl
      simp only [prepend,word_nil,if_neg ne,no,focus,Nat.add_sub_add_right,ents,empty,
        List.map_nil,List.nil_append,zz,listed,repl _ pr,cols,List.map_cons]
      rfl
    · rename_i e
      apply regular _ _ _ _ _ _ pr _ own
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
end R5Series.Exit
