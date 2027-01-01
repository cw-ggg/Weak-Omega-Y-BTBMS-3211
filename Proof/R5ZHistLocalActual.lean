import R5ZHistLocalPush
/-! 主入口。标准初表无需假设逐笔 Check、Prices 或删冠边界，仅余非首笔的实冠同出口界。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem physical_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E o))
    (se : Sealed A (forest (b::(Phys.body E o).cols))) (top : Tops (A.length+1) (Phys.body E o))
    (e : Entrance A b (Phys.body E o)) (run : execute A b (Phys.body E o) = some L) :
    Physical A b (Phys.body E o) L :=
  physical (native std st get active cap se top) e (native_ranked std st get) (native_store std st get) run

theorem from_old (h : Host A b) (p : Physical A b D L)
    (old : L.IsChain (fun _ u => AtCrown A b u)) : L.IsChain (fun _ u => Own A b u) := by
  rw [List.isChain_iff_getElem] at old ⊢
  intro i y
  exact from_crown h (p.finished.trace.each _ (List.getElem_mem y)).1 (old i y)

theorem inverse_local (h : Start A b D) (e : Entrance A b D) (r : Ranked (A.length+1) D.cols)
    (s : Store A b D) (run : execute A b D = some L)
    (firstPay : ∀ t T, L = t::T → Initial A b D t.fee ∧ AtCrown A b t)
    (old : L.IsChain (fun _ u => AtCrown A b u)) :
    Finished A b D L ∧ ∀ t ∈ L, Returns A b D (log A.length L) t.new := by
  have p := physical h e r s run
  refine ⟨p.finished,settle h.host p run ?_ (from_old h.host p old)⟩
  intro t T y
  have m : t ∈ L := by rw [y];exact List.mem_cons_self
  have w := (p.finished.trace.each _ m).1
  obtain ⟨a,g⟩ := firstPay _ _ y
  rw [y] at run
  have v := p.finished.trace.moves
  exact pay_push h.host p.finished m (p.each _ m).2.1 (original_before h.host w (first run) v.undo v.early a)
    (from_crown h.host w g)

theorem actual_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E o))
    (se : Sealed A (forest (b::(Phys.body E o).cols))) (top : Tops (A.length+1) (Phys.body E o))
    (e : Entrance A b (Phys.body E o)) (run : execute A b (Phys.body E o) = some L)
    (old : L.IsChain (fun _ u => AtCrown A b u)) :
    Finished A b (Phys.body E o) L ∧ ∀ t ∈ L, Returns A b (Phys.body E o) (log A.length L) t.new := by
  have h := (native std st get active cap se top).host
  have p := physical_native std st get active cap se top e run
  refine ⟨p.finished,settle h p run ?_ (from_old h p old)⟩
  intro t T y
  have m : t ∈ L := by rw [y];exact List.mem_cons_self
  rw [y] at run
  exact pay_first std st get h p.finished m (p.each _ m).2.1 (first run)

end R5Z.HistLocal
