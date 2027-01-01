import R5ZEvenBodyNative
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace R5ZEvenBody
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT R5ZStableCrownBT
open R5ZStableInflate (RootTop)

variable {n : ℕ} {A : Stack} {s : List Key}

theorem pair_body (n : ℕ) (x : ℕ) (h : x ≤ 3) : PhysBT.body x (pairs n) = forest (pairs n) := by
  have t : ∀ c ∈ pairs n, PhysBT.below x c = true := by
    intro c m;rw [(List.mem_replicate.mp m).2];exact decide_eq_true h
  have l := List.takeWhile_append_of_pos t (l₂:=[])
  rw [List.append_nil] at l;exact congrArg forest (by simpa using l)

theorem kept_body (n : ℕ) : PhysBT.body 2 (kept n) = forest (kept n) :=
  congrArg (fun f : Forest => forest (bar 2 3 :: f.cols)) (pair_body n 2 (by decide))

theorem child_body (n : ℕ) : PhysBT.body 1 (child n) = forest (child n) :=
  congrArg (fun f : Forest => forest (bar 1 2 :: bar 2 3 :: f.cols)) (pair_body n 1 (by decide))

theorem root_body (n : ℕ) : PhysBT.body 0 (rows n) = forest (rows n) :=
  congrArg (fun f : Forest => forest (bar 0 3 :: bar 1 2 :: bar 2 3 :: f.cols)) (pair_body n 0 (by decide))

theorem leaf_body (n z : ℕ) (h : 3 < z) : PhysBT.body z (pairs n) = Tree.empty := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [PhysBT.body,pairs,List.replicate_succ,List.takeWhile_cons,if_neg]
    · rfl
    exact fun a => h.not_ge (of_decide_eq_true a)

theorem tail_menu (n : ℕ) : menu 3 (forest (pairs n)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s m
  unfold menu at m
  split at m
  · obtain ⟨⟨B,c,F,v,u⟩,big,_⟩ := candidate_iff.mp m
    rcases v.cases' with ⟨T,e,_⟩|⟨P,a,T,p,H,U,e,g,k,_⟩
    · have a : c ∈ pairs n := by rw [e];simp
      rw [(List.mem_replicate.mp a).2] at u
      change s ∈ [fee 1,two] at u
      rcases List.mem_cons.mp u with rfl|t
      · exact big.not_ge (gt 1).le
      exact big.not_ge (List.mem_singleton.mp t).le
    have b : a ∈ pairs n := by rw [e];simp
    rw [(List.mem_replicate.mp b).2] at g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp g).2
    exact (empty_no_place k).elim
  contradiction

theorem shape (n : ℕ) : ∀ c ∈ rows n, ∃ p, c = bar p 2 ∨ c = bar p 3 := by
  intro c m
  simp only [rows,child,kept,pairs,List.mem_cons,List.mem_replicate] at m
  rcases m with rfl|rfl|rfl|⟨_,rfl⟩
  · exact ⟨0,.inr rfl⟩
  · exact ⟨1,.inl rfl⟩
  · exact ⟨2,.inr rfl⟩
  exact ⟨3,.inl rfl⟩

theorem bare (n : ℕ) : ∀ c ∈ rows n, ∀ e ∈ c, e.2 = Tree.empty := by
  intro c m e i
  obtain ⟨p,rfl|rfl⟩ := shape n c m <;> exact congrArg Prod.snd (List.mem_replicate.mp i).2

theorem only_key (n x : ℕ) {T : Stack} (sub : T ⊆ rows n) {s : List Key}
    (m : s ∈ menu x (forest T)) : s = fee 3 := by
  unfold menu at m
  split at m
  · obtain ⟨⟨B,c,F,v,u⟩,big,_⟩ := candidate_iff.mp m
    obtain ⟨U,e⟩ := R5ZFullBTPair.surface (by
      intro a k z f;rw [bare n a (sub k) z f];exact ⟨0,by simp [Tree.empty,Tree.cols]⟩) v u big
    obtain ⟨p,h⟩ := shape n c (sub (by rw [e];simp))
    have y : s ∈ [fee 1,two,fee 3] := by
      rcases h with rfl|rfl
      · change s ∈ [fee 1,two] at u
        exact (List.mem_append_left [fee 3] u)
      exact u
    rcases List.mem_cons.mp y with rfl|t
    · exact (big.not_ge (gt 1).le).elim
    rcases List.mem_cons.mp t with rfl|t
    · exact (lt_irrefl _ big).elim
    exact List.mem_singleton.mp t
  contradiction

theorem root_menu (n : ℕ) : menu 0 (forest (rows n)) = [fee 3] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (List.pairwise_singleton _ _)
  intro s;rw [List.mem_singleton]
  refine ⟨only_key n 0 (by intro _ h;exact h),?_⟩
  rintro rfl;rw [menu,if_pos (by rfl),candidate_iff]
  exact ⟨⟨[],_,_,here 1 [] (bar 0 3) (child n),by decide +kernel⟩,(key_fee 0 0).2⟩

theorem child_menu (n : ℕ) : menu 1 (forest (child n)) = [fee 3] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (List.pairwise_singleton _ _)
  intro s;rw [List.mem_singleton]
  refine ⟨only_key n 1 (by intro _ h;exact List.mem_cons_of_mem _ h),?_⟩
  rintro rfl;rw [menu,if_pos (by rfl),candidate_iff]
  exact ⟨⟨_,_,_,here 2 [bar 1 2] (bar 2 3) (pairs n),by decide +kernel⟩,(key_fee 1 0).2⟩

theorem no_high (n : ℕ) : top 0 (fee 3) (rows n) = [] := by
  simp [rows,top,spanHigh,show test 0 (fee 3) 1 (bar 0 3) = false by decide +kernel]

theorem inner_stop (n : ℕ) : top 1 (fee 3) (child n) = [] := by
  simp [child,top,spanHigh,show test 1 (fee 3) 2 (bar 1 2) = false by decide +kernel]

theorem draw (n : ℕ) : Draw 0 [] (fee 3) (forest (rows n)) [] (child n) Tree.empty := by
  refine ⟨bare_gate 0 _,(no_high n).symm,?_,(inner_stop n).symm⟩
  rw [bottom,Tree.cols,no_high,bare_crown];rfl

theorem root_guard (n : ℕ) : GuardSkip [] [] (forest (rows n)) := by
  intro t m
  rw [List.length_nil,root_menu] at m
  rw [List.mem_singleton.mp m]
  refine ⟨fun _ => no_high n,.flat (G:=Tree.empty) (draw n) ?_ le_rfl⟩
  change Closes _ (project 0 (shift 0 1 Tree.empty)) Tree.empty
  rw [project_shift];exact .empty

theorem descend (n : ℕ) : Descend (forest (rows n)) (menu 0 (forest (rows n))) (forest (rows n)) := by
  obtain ⟨g,x,s⟩ := HistStart.port_exists (key_fee 0 0)
  rw [root_menu]
  refine .step .nil (.keep (bare_gate 0 _) x s ?_)
  rw [Tree.cols,no_high];exact empty_fixed _ _

theorem leaves (n : ℕ) (A : Stack) (h : 3 < A.length) : Quiet A (pairs n) := by
  induction n generalizing A with
  | zero => exact .nil
  | succ n ih =>
    change Quiet A (bar 3 2 :: pairs n)
    refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨3,Tree.empty,_,rfl,.inl rfl⟩) ?_ (ih _ (by simp;omega))
    · cases n with
      | zero => simp [pureTop,unmarked,pairs,Tree.cols]
      | succ n =>
        have p : PhysBT.parent (priceRow (A.length + 1) (bar 3 2)) 0 = some 3 := rfl
        simp [pureTop,unmarked,pairs,List.replicate_succ,Tree.cols,p,h.ne,guard]
    · rw [leaf_body _ _ h];exact guard_end _ _
    intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

theorem kept_quiet (n : ℕ) : Quiet [[],bar 0 3,bar 1 2] (kept n) := by
  refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨2,Tree.empty,_,rfl,.inl rfl⟩) ?_ (leaves _ _ (by decide))
  · cases n with
    | zero => rfl
    | succ n => exact (by decide +kernel : pureTop 3 (bar 2 3) (forest [bar 3 2]) = none)
  · intro s m;change s ∈ menu 3 (PhysBT.body 3 (pairs n)) at m
    rw [pair_body _ 3 le_rfl,tail_menu] at m;contradiction
  intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

theorem kept_guard (n : ℕ) : GuardSkip [[],bar 0 3] (bar 1 2) (forest (kept n)) := by
  intro s m
  rw [only_key n 2 (T:=kept n) (by intro _ h;exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) m]
  have no : top 2 (fee 3) (kept n) = [] := by
    simp [kept,top,spanHigh,show test 2 (fee 3) 3 (bar 2 3) = false by decide +kernel]
  have stop : top 3 (fee 3) (pairs n) = [] := by
    cases n with
    | zero => rfl
    | succ n => simp [pairs,List.replicate_succ,top,spanHigh,
        show test 3 (fee 3) 4 (bar 3 2) = false by decide +kernel]
  have rd : Draw 2 (bar 1 2) (fee 3) (forest (kept n)) [] (pairs n) Tree.empty := by
    refine ⟨⟨by decide +kernel,fun _ => ?_⟩,no.symm,?_,stop.symm⟩
    · exact (by decide +kernel : pureTop 2 (bar 1 2) (forest [bar 2 3]) ≠ some (fee 3))
    rw [bottom,Tree.cols,no,show History.crown 2 (bar 1 2) (fee 3) [] = bar 2 3 by decide +kernel];rfl
  refine ⟨fun _ => no,.flat (G:=Tree.empty) rd ?_ le_rfl⟩
  change Closes _ (project 2 (shift 2 1 Tree.empty)) Tree.empty
  rw [project_shift];exact .empty

theorem shut (n : ℕ) : ¬ Allowed 1 (bar 0 3) (forest (child n)) (fee 3) :=
  fun a => (by decide +kernel : ¬port (priceRow 1 (bar 0 3)) (fee 3) = true) a.1

theorem quiet (n : ℕ) : Quiet [[]] (rows n) := by
  refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨0,Tree.empty,_,rfl,.inl rfl⟩) ?_ ?_
  · exact (by decide +kernel : pureTop 1 (bar 0 3) (forest [bar 1 2]) = none)
  · intro s m;rw [List.length_singleton,child_body,child_menu] at m
    rw [List.mem_singleton.mp m, List.length_singleton,child_body]
    exact ⟨fun a => (shut n a).elim,.skip (fun a => shut n a.1)⟩
  · intro e m;rw [(List.mem_replicate.mp m).2];exact .nil
  refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨1,Tree.empty,_,rfl,.inl rfl⟩) ?_ (kept_quiet n)
  · exact (by decide +kernel : pureTop 2 (bar 1 2) (forest [bar 2 3]) = none)
  · change GuardSkip _ _ (PhysBT.body 2 (kept n));rw [kept_body];exact kept_guard n
  intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

theorem passes (n : ℕ) : Inflate (table n) (table n) ∧ Deflate (table n) (table n) := by
  have t : pureTop 0 [] (forest (table n).cols.tail) = none := no_pure 0 _
  have g : GuardSkip [] [] (PhysBT.body 0 (table n).cols.tail) := by
    change GuardSkip _ _ (PhysBT.body 0 (rows n))
    rw [root_body];exact root_guard n
  exact ⟨⟨⟨rfl,rfl,by rw [t]⟩,rfl,quiet n,g,.inl rfl⟩,
    ⟨rfl,.inl rfl,g.run,quiet n,rfl,rfl,by rw [t]⟩⟩

theorem inflate_iff (n : ℕ) (J : Forest) : Inflate (decodeHead (head n)) J ↔ J = table n := by
  have ok : Inflate (decodeHead (head n)) (table n) := by rw [decoded];exact (passes n).1
  exact ⟨fun i => (R5ZStableInflate.first_apply (real n) (stable_head n) (finite n)).unique i.1 ok.1,
    by rintro rfl;exact ok⟩

theorem deflate_iff (n : ℕ) (E : Forest) : Deflate (table n) E ↔ E = table n :=
  ⟨fun i => undo_unique i.2.2.2.2 (passes n).2.2.2.2.2,by rintro rfl;exact (passes n).2⟩

/-- 列 3 虽有第三裸，发送到的列 2 无出口。 -/
theorem active (n i : ℕ) : Public (table n).cols i ↔ i ≤ 1 := by
  have off : ¬ Public (table n).cols 2 := by
    intro p;cases p with
    | next _ g _ =>
      rw [show PhysBT.send (PhysBT.read (table n).cols 2) two = none from
        (by decide +kernel : PhysBT.send (PhysBT.row 2 (bar 1 2)) two = none)] at g;contradiction
  match i with
  | 0 => exact iff_of_true .stop (by decide)
  | 1 => exact iff_of_true (.next (by decide : 0 < 1) (R5ZStableInflate.send_bar 0 1 0) .stop) le_rfl
  | 2 => exact iff_of_false off (by decide)
  | 3 =>
    refine iff_of_false ?_ (by decide)
    intro p;cases p with
    | next _ g t =>
      have e := Option.some.inj ((R5ZStableInflate.send_bar 2 3 0).symm.trans g)
      exact off (e.symm ▸ t)
  | i+4 =>
    refine iff_of_false ?_ (by omega)
    intro p;cases p with
    | next _ g _ =>
      change PhysBT.send (PhysBT.row (i+4) ((pairs n)[i]?.getD [])) two = _ at g
      by_cases h : i < n
      · have a : (pairs n)[i]? = some (bar 3 2) := by simp [pairs,h]
        rw [a,Option.getD_some] at g
        have k : PhysBT.send (PhysBT.row (i+4) (bar 3 2)) two = none := by
          exact (by decide +kernel : PhysBT.send (PhysBT.row 4 (bar 3 2)) two = none)
        rw [k] at g;contradiction
      rw [List.getElem?_eq_none (by simpa [pairs] using le_of_not_gt h),Option.getD_none] at g
      rw [show PhysBT.send (PhysBT.row (i+4) []) two = none from
        (by decide +kernel : PhysBT.send (PhysBT.row 4 []) two = none)] at g;contradiction

end R5ZEvenBody
