import R5ZHistLocalResult
/-! 不使用生成段的换父比较，仅用传递的同付款上限做补链结算。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem charge_checks (h : Host A b) (f : Finished A b D L) (m : t ∈ L) (u : Store A b t.new) :
    Checks A.length (finalBody A.length D L) (A ++ [b]) t.new :=
  row_checks h.sound (f.trace.each _ m).2.2.1.2 (actual_costs h f m u)

theorem pay_first (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (h : Host A b) (f : Finished A b (Phys.body E o) L) (m : t ∈ L)
    (u : Store A b t.new) (pre : t.before = Phys.body E o) :
    Returns A b (Phys.body E o) (log A.length L) t.new := by
  have w := (f.trace.each _ m).1
  have sel := w.read.selection
  rw [pre] at sel
  obtain ⟨g,src⟩ := sel.native std st get w.key.1 w.key.2.2 w.close (.inr ⟨st.len,rfl⟩) f.trace.moves le_rfl
  exact fun _ _ _ _ => recover f.account (List.prefix_refl _) g
    (fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩) src (charge_checks h f m u)
    (masks_of_limits _ _ (by simpa using f.limits _ m))

theorem pay_push (h : Host A b) (f : Finished A b D L) (m : t ∈ L) (u : Store A b t.new)
    (old : Before A b D (log A.length L) t) (own : Own A b t) :
    Returns A b D (log A.length L) t.new := by
  obtain ⟨w,o,_⟩ := f.trace.each _ m
  have g : Action A b t.fee t.read t.new :=
    ⟨h.sound,w.key.1,w.key.2.1,w.key.2.2,w.read.formed o.fit.1,w.close⟩
  have book : Booked A.length A.length t.fee t.new (log A.length L) :=
    fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩
  intro B c F i v e n k
  have y := survey (by simp : A.length < (A ++ [b]).length) g.form (.inr g.close) _ _ _ v
  exact f.account.reduce (List.prefix_refl _) (charge_checks h f m u) v y e n k
    (fun _ _ _ _ _ a b r s t e _ _ => window f.account w g book old own
      (masks_of_limits _ _ (by simpa using f.limits _ m)) a b r s t e)

theorem pay_raise (h : Host A b) (f : Finished A b D L) (m : t ∈ L) (k : u ∈ L)
    (eq : u.before = t.result A.length) (lt : t.fee < u.fee)
    (st : Store A b u.new) (low : Low A.length t) (frame : Framed (HistRun.anchor A.length u+1) (area A.length u))
    (own : Own A b u) (done : Returns A b D (log A.length L) t.new) :
    Returns A b D (log A.length L) u.new := by
  obtain ⟨w,o,n,_⟩ := f.trace.each _ k
  have sel := selection_previous w eq lt low
  have pay := (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).before
  exact pay_push h f k st (prior h o w pay (actual_within w o.fit frame) (f.trace.each _ m).2.2.1.2 sel
    f.trace.moves.early done) own

structure Physical (A : Stack) (b : Column) (D : Forest) (L : List Patch) : Prop where
  finished : Finished A b D L
  last : Entrance A b (finalBody A.length D L)
  ordered : Ranked (A.length+1) (finalBody A.length D L).cols
  each : ∀ t ∈ L, Check A b t ∧ Store A b t.new ∧ SiblingAfter A.length b t ∧ Low A.length t ∧
    Framed (HistRun.anchor A.length t+1) (area A.length t)

theorem physical (h : Start A b D) (e : Entrance A b D) (r : Ranked (A.length+1) D.cols)
    (s : Store A b D) (run : execute A b D = some L) : Physical A b D L := by
  have q := checks h e run
  have f := HistRun.complete h run q
  obtain ⟨o,p⟩ := ranks h.host h.entry r run q
  obtain ⟨l,c⟩ := carry h.host h.entry e run
  have a := all_store h.host f run q s (fun t m => (p t m).2.2)
  exact ⟨f,l,o,fun t m => ⟨q _ m,a _ m,(p _ m).2.1,(p _ m).2.2,(c _ m).2.2.2.2⟩⟩

theorem settle (h : Host A b) (p : Physical A b D L) (run : execute A b D = some L)
    (firstPay : ∀ t T, L = t::T → Returns A b D (log A.length L) t.new)
    (next : L.IsChain (fun _ u => Own A b u)) : ∀ t ∈ L, Returns A b D (log A.length L) t.new := by
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) run)
  have step := List.isChain_iff_getElem.mp next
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
    exact pay_raise h p.finished u m (ord i k).1 (ord i k).2 (p.each _ m).2.1 (p.each _ u).2.2.2.1
      (p.each _ m).2.2.2.2 (step i k) (ih a u)

end R5Z.HistLocal
