import R5ZEvenBTNative
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace R5ZEvenBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT R5ZStableCrownBT
open R5ZStableInflate (RootTop)

variable {n : ℕ} {A : Stack} {s : List Key}

theorem pair_body (n : ℕ) (x : ℕ) (h : x ≤ 1) : PhysBT.body x (pairs n) = forest (pairs n) := by
  have t : ∀ c ∈ pairs n, PhysBT.below x c = true := by
    intro c m;rw [(List.mem_replicate.mp m).2];exact decide_eq_true h
  have l := List.takeWhile_append_of_pos t (l₂:=[])
  rw [List.append_nil] at l;exact congrArg forest (by simpa using l)

theorem root_body (n : ℕ) : PhysBT.body 0 (rows n) = forest (rows n) := by
  exact congrArg (fun f : Forest => forest (bar 0 3 :: f.cols)) (pair_body n 0 (by decide))

theorem leaf_body (n z : ℕ) (h : 1 < z) : PhysBT.body z (pairs n) = Tree.empty := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [PhysBT.body,pairs,List.replicate_succ,List.takeWhile_cons,if_neg]
    · rfl
    exact fun a => h.not_ge (of_decide_eq_true a)

theorem tail_menu (n : ℕ) : menu 1 (forest (pairs n)) = [] := by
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

theorem root_menu (n : ℕ) : menu 0 (forest (rows n)) = [fee 3] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (List.pairwise_singleton _ _)
  intro s
  rw [menu,if_pos (by rfl),candidate_iff,List.mem_singleton]
  constructor
  · rintro ⟨⟨B,c,F,v,u⟩,big,_⟩
    rcases v.cases' with ⟨T,e,_⟩|⟨P,a,T,p,H,U,e,g,k,_⟩
    · have a : c ∈ rows n := by rw [e];simp
      rcases List.mem_cons.mp a with rfl|m
      · change s ∈ [fee 1,two,fee 3] at u
        rcases List.mem_cons.mp u with rfl|t
        · exact (big.not_ge (gt 1).le).elim
        rcases List.mem_cons.mp t with rfl|t
        · exact (lt_irrefl _ big).elim
        exact List.mem_singleton.mp t
      rw [(List.mem_replicate.mp m).2] at u
      change s ∈ [fee 1,two] at u
      rcases List.mem_cons.mp u with rfl|t
      · exact (big.not_ge (gt 1).le).elim
      exact (big.not_ge (List.mem_singleton.mp t).le).elim
    have b : a ∈ rows n := by rw [e];simp
    have h : H = Tree.empty := by
      rcases List.mem_cons.mp b with rfl|m
      · exact (Prod.mk.inj (List.mem_replicate.mp g).2).2
      rw [(List.mem_replicate.mp m).2] at g
      exact (Prod.mk.inj (List.mem_replicate.mp g).2).2
    subst H;exact (empty_no_place k).elim
  rintro rfl
  exact ⟨⟨[],_,_,here 1 [] (bar 0 3) (pairs n),by decide +kernel⟩,(key_fee 0 0).2⟩

theorem no_high (n : ℕ) : top 0 (fee 3) (rows n) = [] := by
  simp [rows,top,spanHigh,show test 0 (fee 3) 1 (bar 0 3) = false by decide +kernel]

theorem inner_stop (n : ℕ) : top 1 (fee 3) (pairs n) = [] := by
  cases n with
  | zero => rfl
  | succ n => simp [pairs,List.replicate_succ,top,spanHigh,
      show test 1 (fee 3) 2 (bar 1 2) = false by decide +kernel]

theorem draw (n : ℕ) : Draw 0 [] (fee 3) (forest (rows n)) [] (pairs n) Tree.empty := by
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

theorem leaves (n : ℕ) (A : Stack) (h : 1 < A.length) : Quiet A (pairs n) := by
  induction n generalizing A with
  | zero => exact .nil
  | succ n ih =>
    change Quiet A (bar 1 2 :: pairs n)
    refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨1,Tree.empty,_,rfl,.inl rfl⟩) ?_ (ih _ (by simp;omega))
    · cases n with
      | zero => simp [pureTop,unmarked,pairs,Tree.cols]
      | succ n =>
        have p : PhysBT.parent (priceRow (A.length + 1) (bar 1 2)) 0 = some 1 := rfl
        simp [pureTop,unmarked,pairs,List.replicate_succ,Tree.cols,p,h.ne,guard]
    · rw [leaf_body _ _ h];exact guard_end _ _
    intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

theorem quiet (n : ℕ) : Quiet [[]] (rows n) := by
  refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨0,Tree.empty,_,rfl,.inl rfl⟩) ?_ (leaves _ _ (by decide))
  · cases n with
    | zero => rfl
    | succ n =>
      change pureTop 1 (bar 0 3) (forest (bar 1 2 :: pairs n)) = _
      have t : pureTop 1 (bar 0 3) (forest [bar 1 2]) = none := by decide +kernel
      exact t
  · intro s m;rw [List.length_singleton,pair_body _ 1 le_rfl,tail_menu] at m;contradiction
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

/-- 双裸区没有第三槽或正高，故不再取得公用路径。 -/
theorem active (n i : ℕ) : Public (table n).cols i ↔ i ≤ 1 := by
  cases i with
  | zero => exact iff_of_true .stop (by decide)
  | succ i => cases i with
    | zero => exact iff_of_true (.next (by decide : 0 < 1) (R5ZStableInflate.send_bar 0 1 0) .stop) le_rfl
    | succ i =>
      refine iff_of_false ?_ (by omega)
      intro p
      cases p with
      | next lt g _ =>
        rw [PhysBT.read,Tree.cols,List.getElem?_cons_succ,List.getElem?_cons_succ] at g
        change PhysBT.send (PhysBT.row (i+2) ((pairs n)[i]?.getD [])) two = _ at g
        by_cases h : i < n
        · have a : (pairs n)[i]? = some (bar 1 2) := by
            simp [pairs,h]
          rw [a,Option.getD_some] at g
          have k : PhysBT.send (PhysBT.row (i+2) (bar 1 2)) two = none := by
            exact (by decide +kernel : PhysBT.send (PhysBT.row 2 (bar 1 2)) two = none)
          rw [k] at g;contradiction
        rw [List.getElem?_eq_none (by simpa [pairs] using le_of_not_gt h),Option.getD_none] at g
        rw [show PhysBT.send (PhysBT.row (i+2) []) two = none from
          (by decide +kernel : PhysBT.send (PhysBT.row 2 []) two = none)] at g;contradiction

end R5ZEvenBT
