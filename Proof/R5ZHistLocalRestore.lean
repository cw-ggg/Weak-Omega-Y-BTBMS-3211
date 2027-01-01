import R5ZHistLocalApply
/-! §6.4 单根原生入口。初表只核公用水平列的首欠数额和附高首费。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem settle_margin (h : Host A b) (f : Finished A b D L) (m : t ∈ L) (st : Store A b t.new)
    (old : Before A b D (log A.length L) t)
    (own : Margin (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read) :
    Returns A b D (log A.length L) t.new := by
  obtain ⟨w,o,n,_⟩ := f.trace.each _ m
  have g : Action A b t.fee t.read t.new :=
    ⟨h.sound,w.key.1,w.key.2.1,w.key.2.2,w.read.formed o.fit.1,w.close⟩
  have book : Booked A.length A.length t.fee t.new (log A.length L) :=
    fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩
  intro B c F i v e need k
  have y := survey (by simp : A.length < (A ++ [b]).length) g.form (.inr g.close) _ _ _ v
  exact f.account.reduce (List.prefix_refl _) (charge_checks h f m st) v y e need k
    (fun _ _ _ _ _ a b r s t e q k => margin_window f.account w g book old own
      (masks_of_limits _ _ (by simpa using f.limits _ m)) a b r s t e
      (target_clear (actual_costs h f m st) f.account.cap n.2 a e q k))

theorem restore (h : Host A b) (p : Physical A b D L) (run : execute A b D = some L)
    (old : Margins (A ++ [b]) D.cols)
    (firstPay : ∀ t T, L = t::T → Returns A b D (log A.length L) t.new) :
    ∀ t ∈ L, Returns A b D (log A.length L) t.new := by
  have own := all_margins h p run old
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) run)
  intro t m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  induction i with
  | zero =>
    apply firstPay _ L.tail
    cases L with
    | nil => contradiction
    | cons => rfl
  | succ i ih =>
    have a := Nat.lt_of_succ_lt k
    have u := List.getElem_mem a
    obtain ⟨w,o,n,_⟩ := p.finished.trace.each _ m
    have sel := selection_previous w (ord i k).1 (ord i k).2 (p.each _ u).2.2.2.1
    have pay := (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).before
    have frame := (p.each _ m).2.2.2.2
    exact settle_margin h p.finished m (p.each _ m).2.1
      (prior h o w pay (actual_within w o.fit frame) (p.finished.trace.each _ u).2.2.1.2 sel
        p.finished.trace.moves.early (ih a u)) (own _ m).1

theorem restore_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E o))
    (se : Sealed A (forest (b::(Phys.body E o).cols))) (top : Tops (A.length+1) (Phys.body E o))
    (caps : Caps (A ++ [b]) (Phys.body E o).cols) (run : execute A b (Phys.body E o) = some L) :
    Finished A b (Phys.body E o) L ∧ ∀ t ∈ L, Returns A b (Phys.body E o) (log A.length L) t.new := by
  have h := (native std st get active cap se top).host
  have p := complete_native std st get active cap se top caps run
  refine ⟨p.finished,restore h p run (native_margins std st get) ?_⟩
  intro t T y
  have m : t ∈ L := by rw [y];exact List.mem_cons_self
  rw [y] at run
  exact pay_first std st get h p.finished m (p.each _ m).2.1 (first run)

end R5Z.HistLocal
