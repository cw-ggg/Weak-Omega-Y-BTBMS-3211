import R5ZFrontProtectNext
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}

def PlainUntil (x : ℕ) (L : List Patch) (t : Patch) :=
  ∀ u ∈ L, u.fee ≤ t.fee → ∃ F, u.read = shift x 1 F

theorem Invariant.weaken {a b : Prop} (h : Invariant S D s a) (u : b → a) : Invariant S D s b :=
  fun _ _ _ _ pos e pub gate sc k => h _ _ _ _ pos e pub gate sc (k.imp_left u)

/-- 对实写日志按序归纳。高门可以完全不在初始清单中。 -/
theorem log_invariant (start : Start A b D) (surf : SurfaceRows A b D)
    (ph : HistLocal.Physical A b D L) (run : execute A b D = some L) (k : KeyOK A.length s) :
    ∀ t ∈ L, t.fee < s → Invariant (A ++ [b]) t.new s (PlainUntil A.length L t) := by
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) run)
  intro t m
  have active : menu A.length D ≠ [] := fun e => List.not_mem_nil (e ▸ (written run _ m).1)
  have begin := initial start.entry.fit surf k active
  obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
  induction i with
  | zero =>
    intro lt
    obtain ⟨w,o,_⟩ := ph.finished.trace.each _ m
    have u : L = L[0]::L.tail := by cases L with | nil => contradiction | cons => rfl
    have sel := w.read.selection
    rw [HistRun.first (u ▸ run : exec A b (menu A.length D) D = some (L[0]::L.tail))] at sel
    have h := begin.read start.host sel ⟨w.key.2.1,w.key.2.2,w.key.1⟩ k.2.2
    exact (h.write start.host o w k lt).weaken fun a => ⟨trivial,a _ m le_rfl⟩
  | succ i ih =>
    intro lt
    obtain ⟨w,o,_⟩ := ph.finished.trace.each _ m
    obtain ⟨prev,step⟩ := ord i l
    have u := List.getElem_mem (Nat.lt_of_succ_lt l)
    have old := ih _ u (step.trans lt)
    have sel := selection_previous w prev step (ph.each _ u).2.2.2.1
    have h := old.read start.host sel ⟨w.key.2.1,w.key.2.2,w.key.1⟩ k.2.2
    exact (h.write start.host o w k lt).weaken fun a =>
      ⟨fun _ v y => a _ v (y.trans step.le),a _ m le_rfl⟩

theorem new_closed (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (check : Check A b t) : Sealed (A ++ [b]) t.new :=
  w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 check.weak w.close

theorem stop_back (fit : Fit (x+1) D) (strict : top x s D.cols ≠ D.cols) : BackTo x (bottom x s D.cols) := by
  have e := (divide x s D.cols).symm
  cases a : bottom x s D.cols with
  | nil => rw [a,List.append_nil] at e;exact (strict e.symm).elim
  | cons c T =>
    rw [a] at e
    have live := (read_fit (by rw [HistRun.unpack];exact fit) e).live
    obtain ⟨u,U,rfl⟩ := List.exists_cons_of_ne_nil live
    refine ⟨_,_,u.1,rfl,rfl,le_of_not_gt ?_⟩
    intro l
    exact (read_high _ _ _ _).2.2 _ _ e (.inl ⟨_,rfl,l⟩)

/-- 高段没有用尽新段时，不要求本门存在于原菜单，也不要求投影避开旧号。 -/
theorem next_fixed (start : Start A b D) (surf : SurfaceRows A b D)
    (ph : HistLocal.Physical A b D L) (run : execute A b D = some L)
    (k : KeyOK A.length s) (u : t ∈ L) (lt : t.fee < s)
    (case0 : PlainUntil A.length L t ∨ top A.length s t.new.cols ≠ t.new.cols) :
    FixedIfOpen A b t.new s := by
  intro gate _ g gx gs
  obtain ⟨w,o,f,_⟩ := ph.finished.trace.each _ u
  have closed := new_closed start.host w o (ph.each _ u).1
  rw [← HistRun.unpack t.new] at closed
  have law := log_invariant start surf ph run k t u lt
  have q := law [] A.length _ _ (by simp) (divide A.length s t.new.cols).symm
  rw [List.append_nil,read_end] at q
  exact q start.host.active gate.1 (HistRun.scanned _ _ _) (case0.imp_right (stop_back f))
    (shorter_formed f.1 (read_high _ _ _ _).1.subset) (high_closed closed (by simp) _) g gx gs
end R5ZFrontProtect
