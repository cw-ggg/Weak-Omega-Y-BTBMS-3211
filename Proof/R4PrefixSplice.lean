import R4PrefixColumns

/-! An ordinary positive step keeps the shell and appends only heads with smaller parents. -/
set_option autoImplicit false
namespace R4Prefix.Ctx
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open TBMS TBMS.Bands TBMS.Geometry TBMS.PTO
variable {k j r n : Nat} {x b : Expr} {c : Column} {f : Focus} {es : List Entry}

/-- All enclosing addresses strictly exceed `r`. -/
noncomputable def Free : {k : Nat} → Ctx k → Nat → Prop
  | _, .root, _ => True
  | _, @push k C b _ _, r => r < k + b.columns.length + 1 ∧ C.Free r

theorem Free.mono {C : Ctx k} (h : C.Free r) (l : j ≤ r) : C.Free j := by
  induction C with
  | root => trivial
  | push _ _ _ _ ih => exact ⟨l.trans_lt h.1,ih h.2⟩

/-- Only immediate parents are bounded. The attached heights can be arbitrarily deep. -/
def Below (r : Nat) (es : List Entry) := ∀ e ∈ es, e.1 < r

private theorem high_bound (h : Below r es) (m : Nat) :
    Below r (es.map (fun e => (e.1,raise r m e.2))) := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  exact h u hu

private theorem insert_bound (h : Below r es) (m j : Nat) (cs : List Column) :
    Below r (insertHigh r m j cs es) := by
  unfold insertHigh
  cases eq : Column.ofEntries es with
  | nil => simp [Below]
  | snoc c v h' =>
    have t := congrArg Column.entries eq
    rw [entries_of_list,Column.entries] at t
    rw [t] at h
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact high_bound (es := c.entries) (fun e he => h e (List.mem_append_left _ he)) m e he
    · obtain rfl := List.mem_singleton.mp he
      exact h (v,h') (by simp)

private theorem loop_bound (h : Below f.root es) (after : Expr) :
    ∃ d ds us, loop f after es 0 1 = d :: ds ∧ d.entries = f.below.entries ++ us ∧
      Below f.root us := by
  rw [loop,prepend]
  dsimp only
  split
  · refine ⟨_,_,_,rfl,?_,insert_bound h (1*(f.tail-f.root)) f.level []⟩
    rw [entries_of_list,Nat.zero_mul,low_zero,loop]
  · refine ⟨_,_,_,rfl,?_,high_bound h (1*(f.tail-f.root))⟩
    rw [entries_of_list,Nat.zero_mul,low_zero]

private theorem run_map (C : Ctx k) (l : locate k x = some f) (ns : f.special = false)
    (lo : k < f.root) : Raw.fs (C.fill x) 1 = (run k x 1).map C.fill := by
  induction C generalizing x f with
  | root => cases h : run 0 x 1 <;> simp [Raw.fs,h]
  | @push k C b c p ih =>
    rw [push_fill,ih (f := above f) (by rw [locate,l]) ns (show k < f.root by omega)]
    rw [run,l]
    simp [ns,lo,Option.map_map,Function.comp_def]
    rfl

private theorem local_run (l : locate k x = some f) (ns : f.special = false)
    (hi : f.root ≤ k+x.columns.length) : run k x 1 = splice k x f 1 := by
  cases x with
  | nil => simp [locate] at l
  | snoc b c =>
    cases c with
    | nil => simp [locate] at l
    | snoc c p h =>
      rw [locate] at l
      rw [run]
      cases e : locate (k+b.columns.length+1) h with
      | none =>
        rw [e] at l
        obtain rfl := Option.some.inj l
        dsimp only at ns
        simp only [ns]
      | some q =>
        rw [e] at l
        obtain rfl := Option.some.inj l
        change q.special = false at ns
        have hq : ¬ k + b.columns.length + 1 < q.root := by
          simp only [above,Expr.columns,List.length_append,List.length_singleton] at hi
          omega
        simp [ns,hq]

private theorem local_copy (C : Ctx k) (g : Generated (C.fill x)) (l : locate k x = some f)
    (ns : f.special = false) (lo : k < f.root) (hi : f.root ≤ k+x.columns.length)
    (live : f.root < k+x.columns.length ∨ ∃ y, Raw.fs (C.fill x) 1 = some y) :
    ∃ d ds us, Raw.fs (C.fill x) 1 = some (C.fill (replace 0 0 (d::ds) f.level x)) ∧
      d.entries = f.below.entries ++ us ∧ Below f.root us := by
  have r := C.run_map l ns lo
  rw [local_run l ns hi] at r
  obtain ⟨A,o⟩ := C.ok g
  obtain ⟨s,T,t,_⟩ := found o l
  have lt := (last_fits (at_site t o)).2.1
  change f.root < f.tail at lt
  have i : f.root-k-1 < x.columns.length := by omega
  obtain ⟨b,len,eq⟩ := decomp x i
  rw [eq] at o
  have chk := (ok_snoc.mp (ok_app.mp o).1).2
  rw [len,show k+(f.root-k-1)+1=f.root by omega] at chk
  unfold splice at r
  rw [if_neg (by omega)] at r
  dsimp only at r
  split at r
  next bad =>
    rcases live with h|⟨y,h⟩
    · have nil := congrArg Expr.columns bad.2.1
      rw [TBMSY.Band.list_columns,Expr.columns,List.drop_eq_nil_iff] at nil
      omega
    · rw [h] at r; contradiction
  rw [List.getElem?_eq_getElem i,Option.getD_some,Option.map_some] at r
  have bd : Below f.root (remnant f x.columns[f.root-k-1]) := by
    intro e he
    exact (chk.2 e ((retained _ _ _ _).subset he)).2.1
  obtain ⟨d,ds,us,h,e,sub⟩ := loop_bound bd (Expr.ofColumns (x.columns.drop (f.root-k)))
  unfold remnant at h
  rw [h] at r
  exact ⟨_,_,_,r,e,sub⟩

private theorem copy (C : Ctx k) (g : Generated (C.fill x)) (l : locate k x = some f)
    (ns : f.special = false) (pos : 0 < f.root) (hi : f.root ≤ k+x.columns.length)
    (live : C.Free f.root ∧ f.root < k+x.columns.length ∨ ∃ y, Raw.fs (C.fill x) 1 = some y) :
    ∃ d ds us, Raw.fs (C.fill x) 1 = some (C.fill (replace 0 0 (d::ds) f.level x)) ∧
      d.entries = f.below.entries ++ us ∧ Below f.root us := by
  induction C generalizing x f with
  | root => exact root.local_copy g l ns pos hi (live.imp_left And.right)
  | @push k C b c p ih =>
    by_cases lo : k + b.columns.length + 1 < f.root
    · exact (C.push b c p).local_copy g l ns lo hi (live.imp_left And.right)
    rw [push_fill] at g live ⊢
    have len : k+(b.snoc (c.snoc p x)).columns.length = k+b.columns.length+1 := by
      simp [Expr.columns,Nat.add_assoc]
    obtain ⟨d,ds,us,e,w,t⟩ := ih g (f := above f) (by rw [locate,l]) ns pos
      (by rw [len]; exact not_lt.mp lo) (live.imp_left (fun h => ⟨h.1.2,len.symm ▸ h.1.1⟩))
    simp only [above,replace,fixed0,fixedCol,bump,Nat.not_lt_zero,if_false,Nat.add_zero] at e
    exact ⟨_,_,_,e,w,t⟩

/-- Perform `[1]` and trim the resulting columns to the first seam. -/
theorem seam (C : Ctx k) (g : Generated (C.fill (b.snoc (c.snoc r .nil)))) (nc : c ≠ .nil)
    (live : C.Free r ∨ ∃ y, Raw.fs (C.fill (b.snoc (c.snoc r .nil))) 1 = some y) :
    ∃ d us, Path (C.fill (b.snoc d)) (C.fill (b.snoc (c.snoc r .nil))) ∧
      d.entries = c.entries ++ us ∧ Below r us := by
  obtain ⟨_,o⟩ := C.ok g
  obtain ⟨pos,bound,_⟩ := last_fits (ok_snoc.mp o).2
  change r < k+b.columns.length+1 at bound
  have hi : r < k+(b.snoc (c.snoc r .nil)).columns.length := by
    simpa [Expr.columns,Nat.add_assoc] using bound
  let f : Focus := ⟨r,k+b.columns.length+1,c,0,false⟩
  have l : locate k (b.snoc (c.snoc r .nil)) = some f := by simp [locate,nc,f]
  obtain ⟨d,ds,us,e,w,t⟩ := C.copy g l rfl pos hi.le (live.imp_left (fun a => ⟨a,hi⟩))
  simp only [f,replace,fixed0] at e
  have step : Raw.Step (C.fill (Expr.ofColumns (b.columns ++ d :: ds)))
      (C.fill (b.snoc (c.snoc r .nil))) := ⟨C.fill_ne (by simp),1,e⟩
  refine ⟨d,us,Relation.ReflTransGen.tail ?_ step,w,t⟩
  apply C.columns (generated g (.single step))
  rw [Expr.columns,TBMSY.Band.list_columns]
  exact ⟨ds,by simp⟩

#print axioms seam
end R4Prefix.Ctx
