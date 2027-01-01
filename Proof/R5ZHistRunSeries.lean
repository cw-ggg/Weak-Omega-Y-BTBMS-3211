import R5ZHistRunCrown
/-! 对一份入场清单逐次反演。低额用上一真实增长支，高额与等额只查当下冠的右界。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x i : ℕ} {A B P : Stack} {a b c : Column} {D G V F H J : Forest} {s Q : List Key}
    {t u : Patch} {L : Log} {K : Menu} {U : List Patch}

structure Prices (x : ℕ) (G : Forest) : Prop where
  siblings : Siblings x G
  switch : Switch x (x+1) G

theorem Finished.push (h : Finished A b D U) (base : Host A b) (m : t ∈ U)
    (cost : Prices A.length t.new) (old : Before A b D (log A.length U) t) (own : Own A b t) :
    Returns A b D (log A.length U) t.new := by
  obtain ⟨w,o,_⟩ := h.trace.each _ m
  have g : Action A b t.fee t.read t.new :=
    ⟨base.sound,w.key.1,w.key.2.1,w.key.2.2,w.read.formed o.fit.1,w.close⟩
  have book : Booked A.length A.length t.fee t.new (log A.length U) :=
    fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩
  intro B c F i v e n k
  have y := survey (by simp : A.length < (A ++ [b]).length) g.form (.inr g.close) _ _ _ v
  exact h.account.reduce (List.prefix_refl _) (h.trace.checks base m cost.siblings cost.switch) v y e n k
    (fun _ _ _ _ _ a b r s t e _ _ => window h.account w g book old own
      (masks_of_limits _ _ (by simpa using h.limits _ m)) a b r s t e)

structure Following (A : Stack) (b : Column) (t u : Patch) : Prop where
  low : Low A.length t
  inside : Within (anchor A.length u) (area A.length u)
  old : AtCrown A b u

theorem Finished.raise (h : Finished A b D U) (base : Host A b) (m : t ∈ U) (l : u ∈ U)
    (step : u.before = t.result A.length) (lt : t.fee < u.fee) (f : Following A b t u)
    (cost : Prices A.length u.new) (done : Returns A b D (log A.length U) t.new) :
    Returns A b D (log A.length U) u.new := by
  obtain ⟨w,o,n,_⟩ := h.trace.each _ l
  have sel := selection_previous w step lt f.low
  have pay := (w.pull base.ear base.sorted o.fit.1 o.fit.2 n.2).before
  exact h.push base l cost (prior base o w pay f.inside (h.trace.each _ m).2.2.1.2 sel h.trace.moves.early done)
    (from_crown base w f.old)

theorem ordered_writes (n : K.Pairwise (· < ·)) (eq : exec A b K D = some U) :
    U.IsChain (fun t u => u.before = t.result A.length ∧ t.fee < u.fee) := by
  induction K generalizing D U with
  | nil => simp only [exec_nil,Option.some.injEq] at eq;subst U;simp
  | cons s K ih =>
    obtain ⟨f,y⟩ := List.pairwise_cons.mp n
    rcases exec_cons eq with ⟨_,e⟩|⟨t,T,rfl,k,e⟩
    · exact ih y e
    obtain ⟨_,rfl,_⟩ := tick_write k
    cases T with
    | nil => simp
    | cons u T =>
      exact List.isChain_cons_cons.mpr ⟨⟨first e,f _ (written e _ List.mem_cons_self).1⟩,ih y e⟩

theorem all_of_first (h : Finished A b D U) (base : Host A b) (eq : execute A b D = some U)
    (next : U.IsChain (Following A b)) (cost : ∀ u ∈ U, Prices A.length u.new)
    (begin : ∀ u T, U = u::T → Returns A b D (log A.length U) u.new) :
    ∀ t ∈ U, Returns A b D (log A.length U) t.new := by
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) eq)
  have follow := List.isChain_iff_getElem.mp next
  intro t m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  induction i with
  | zero =>
    refine begin _ U.tail ?_
    cases U with
    | nil => contradiction
    | cons u T => rfl
  | succ i ih =>
    have a := Nat.lt_of_succ_lt k
    have u := List.getElem_mem k
    exact h.raise base (List.getElem_mem a) u (ord i k).1 (ord i k).2 (follow i k) (cost _ u) (ih a (List.getElem_mem a))

end R5Z.HistRun
