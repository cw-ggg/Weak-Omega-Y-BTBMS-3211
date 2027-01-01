import R5ZFrontFreshForm

/-! 从逐槽付表沿三遍实际回读，连同保留的水平余段一起传界。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5ZFrontFresh
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5ZStableProtectBT (LowPre Pre ReadGuard low_round root_low low_post_unique)
open R5ZStableCrownBT (UndoRoot UndoShift)
open R5ZStableBT (decodeHead)
open R5ZFrontBTReturn (Prepared)
open R5ZFrontBTWindow (window_iff)
variable {A P R T U : Stack} {b : Column} {H D F J K V : Forest} {s : List Key} {L : List Patch}

theorem guard_table (d : Formed (forest R)) (r : ReadGuard A b R T)
    (h : Table (A.length+1) R) : Formed (forest T) ∧ Table (A.length+1) T := by
  rcases r with ⟨_,rfl⟩|⟨_,J,V,⟨L,e,rfl⟩,eq,rfl⟩
  · exact ⟨d,h⟩
  rw [eq,table_split] at h
  rw [eq,form_split,unpack] at d
  obtain ⟨f,t,_⟩ := exec_table e d.1 h.1
  exact ⟨form_split.mpr ⟨by rw [unpack];exact f,d.2⟩,table_split.mpr ⟨t,h.2⟩⟩

theorem pre_table (d : Formed (forest R)) (pre : Pre ReadGuard A R U)
    (h : Table A.length R) : Formed (forest U) ∧ Table A.length U := by
  induction pre with
  | nil => exact ⟨d,h⟩
  | @cons A R T U b r _ _ _ ih =>
    obtain ⟨v,w⟩ := table_cons.mp h
    obtain ⟨ne,ok,m⟩ := form_cons.mp d
    obtain ⟨f,t⟩ := guard_table m r w
    rw [List.length_append,List.length_singleton] at ih
    obtain ⟨a,y⟩ := ih f t
    exact ⟨form_cons.mpr ⟨ne,ok,a⟩,table_cons.mpr ⟨v,y⟩⟩

theorem undo_shift (f : Formed J) (r : UndoShift s J D) (h : Table 1 J.cols) : Table 1 D.cols := by
  have a := r.2
  split at a
  · rename_i hit
    dsimp only at a
    split at a
    · subst D;exact h
    obtain ⟨V,W,_,w,rfl⟩ := a
    obtain ⟨T,t⟩ := List.head?_eq_some_iff.mp hit
    rw [← unpack J,t] at f
    have pr : top 1 s T <+: T := (read_high _ _ _ _).1
    have sub : top 1 s T ⊆ headColumn 0 1 [] s :: T := fun _ m => List.mem_cons_of_mem _ (pr.subset m)
    have vf : Formed (forest (top 1 s T)) := Protect.shorter_formed f sub
    have h' := h
    rw [t,table_cons] at h'
    have u := project_table (A:=[[]]) (w:=0) (by simp) vf (.inl rfl) (h'.2.prefix pr)
    refine table_split.mpr ⟨?_,?_⟩
    · rw [t,List.tail_cons];exact u
    split at w
    · rw [t,List.tail_cons] at w
      have y := h'.2
      rw [w,table_append] at y
      have g := y.2
      rw [show 1+1+V.cols.length=1+(V.cols.length+1) by omega] at g
      exact (table_shift le_rfl).mp g
    rw [w];exact h
  subst D;exact h

theorem undo_table (f : Formed K) (r : UndoRoot (forest ([]::K.cols)) H)
    (h : Table 1 K.cols) : Table 1 H.cols.tail := by
  have a := r.2.2
  cases g : pureTop 0 [] (forest (forest ([]::K.cols)).cols.tail) <;> rw [g] at a
  · subst H;exact h
  obtain ⟨D,b,rfl⟩ := a
  change UndoShift _ (forest K.cols) D at b
  rw [unpack] at b
  exact undo_shift f b h

theorem low_tail (back : LowPre [] J.cols ([]::D.cols)) (h : Table 1 J.cols.tail) : Table 1 D.cols := by
  have g : Table 0 J.cols := by
    generalize J.cols = R at *
    cases back with
    | cons _ eq =>
      obtain rfl := List.map_eq_nil_iff.mp eq
      exact table_cons.mpr ⟨by simp [Prices],h⟩
  exact (table_cons.mp (low_table back g)).2

theorem form_tail (back : LowPre [] J.cols ([]::D.cols)) (h : Formed (forest J.cols.tail)) : Formed D := by
  rw [← unpack D]
  generalize D.cols = T at *
  generalize J.cols = R at *
  cases back with
  | cons action eq _ next =>
    obtain rfl := List.map_eq_nil_iff.mp eq
    rcases action with ⟨_,rfl⟩|⟨_,flag,_⟩
    · exact form_low next h
    have g := flag.2;contradiction

theorem three (back : LowPre [] J.cols ([]::D.cols)) (run : execute [] [] D = some L)
    (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (undo : UndoRoot (forest ([]::K.cols)) H) (d : Formed D) (h : Table 1 J.cols.tail) :
    Table 1 H.cols.tail ∧ ∀ t ∈ L, R5ZFrontBTWindow.fromRow t = true := by
  have old := low_tail back h
  obtain ⟨f,g,_⟩ := exec_table run d old
  obtain ⟨a,t⟩ := pre_table (by rw [unpack];exact f) pre g
  rw [unpack] at a
  exact ⟨undo_table a undo t,source_each run d old⟩

theorem deflate (r : R5ZStableProtectBT.Deflate J H) (f : Formed (forest J.cols.tail))
    (h : Table 1 J.cols.tail) : Table 1 H.cols.tail := by
  obtain ⟨_,_,_,b,e,p,_,u⟩ := r
  exact (three b e p u (form_tail b f) h).1

theorem prepared (d : Prepared H J) (h : Table 1 J.cols.tail) : Table 1 (decodeHead H).cols.tail := by
  obtain ⟨D,K,L,seed,_,low,post,run,pre,undo⟩ := d
  obtain ⟨_,⟨fw,bw⟩,_⟩ := low_round (root_low low) le_rfl
  obtain rfl := low_post_unique fw post
  exact (three ((bw _).mpr rfl) run pre undo seed.start.entry.fit.1 h).1

theorem test_of_table (v : Table 1 (decodeHead H).cols.tail) : R5ZFrontBTWindow.test H = true := by
  have a := v.first
  unfold R5ZFrontBTWindow.test decodeHead at *
  generalize H.cols.tail.map (Tree.mapCol Nat.pred) = R at *
  cases R <;> exact a

theorem prepared_test (d : Prepared H J) (h : Table 1 J.cols.tail) : R5ZFrontBTWindow.test H = true :=
  test_of_table (prepared d h)

theorem window (p : R5ZFrontBTGate.Shape H) (d : Prepared H J) (h : Table 1 J.cols.tail) :
    R5ZFrontBTGate.Window H := (window_iff p).mpr (prepared_test d h)

end R5ZFrontFresh
