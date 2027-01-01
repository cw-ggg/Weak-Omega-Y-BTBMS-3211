import R5ZHistPrefixJoin
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem resultOrder (h : Host A b) (o : Current A b t.before) (ord : Orderly (A.length+1) t.before)
    (w : Write A b t) (fit : Fit (A.length+1) t.new) : Orderly (A.length+1) (t.result A.length) := by
  apply orderAppend (D := t.new) (H := t.suffix) (newOrder h o ord w fit)
  · have y := ord.part (P := t.cut A.length b)
      (F := shift (A.length+1) (t.cut A.length b).length t.suffix) (by rw [w.tail])
    exact Orderly.back le_rfl y
  intro P c R e p f
  have hi := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close fit.2
  exact Nat.succ_le_succ (first_ge (test_below (hi _ _ _ e)) f)

/-- 原菜单上已经实际读过的前缀，允许跳过和平手。 -/
inductive Reach (A : Stack) (b : Column) (D : Forest) : Menu → Forest → Prop where
  | start : Reach A b D (menu A.length D) D
  | skip {s M F} : Reach A b D (s::M) F → Tick A b F s none → Reach A b D M F
  | write {t : Patch} {M} : Reach A b D (t.fee::M) t.before → Write A b t → Reach A b D M (t.result A.length)

variable {M : Menu}

theorem Reach.list (r : Reach A b D M F) : M ⊆ menu A.length D ∧ M.Pairwise (· < ·) := by
  induction r with
  | start => exact ⟨List.Subset.refl _,menu_order _ _⟩
  | skip _ _ ih | write _ _ ih => exact ⟨fun _ e => ih.1 (List.mem_cons_of_mem _ e),(List.pairwise_cons.mp ih.2).2⟩
end R5Z.HistPrefix
