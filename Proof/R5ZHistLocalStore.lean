import R5ZHistLocalRaise
/-! 只从原件或上一笔新段取到下次使用的两份付款上界。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

structure Store (A : Stack) (b : Column) (D : Forest) : Prop where
  root : Front A.length D
  later : Ledger (A ++ [b]) D.cols

theorem read_ledger (h : Host A b) (sel : Selection A b s P V D) (er : Early A.length s)
    (old : Ledger (A ++ [b]) D.cols) :
    Ledger (A ++ [b]) (headColumn A.length (A.length+1) b s :: V.cols) := by
  have y := gap_insert h.sound (by simp) P
  rw [List.length_append,List.length_singleton] at y
  apply ledger_drop_gap y
  rw [List.map_cons,crown_shift h.ear er,← PhysBT.shift_cols]
  apply ledger_drop
  have m := sel.tree
  rw [List.append_assoc,List.singleton_append] at m
  exact ledger_prefix old m

theorem read_root (sel : Selection A b s P V D) (u : Limit A.length (A.length+1) D (budget A.length a)) :
    Limit A.length (A.length+1+1) V (budget A.length a) := by
  let S := P ++ [crown A.length b s P]
  have y : Limit A.length (A.length+1+S.length) (shift (A.length+1) P.length V) (budget A.length a) := by
    intro B c H v i m
    obtain ⟨K,k,_⟩ := in_segment (P := S) sel.tree v
    have l := u _ _ _ k
    rw [List.length_append,← Nat.add_assoc] at l
    exact l _ m
  apply (limit_move (d := P.length) (Nat.le_succ (A.length+1))).mp
  rw [shiftVal,if_neg (Nat.not_succ_le_self _),budget_stable _ _ (Nat.lt_succ_self _)]
  rw [show A.length+1+S.length=A.length+1+1+P.length by simp [S];omega] at y
  exact y

theorem write_store (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (n : Fit (A.length+1) t.new) (c : Check A b t)
    (pre : D.cols <+: t.before.cols) (sel : Selection A b t.fee t.kept t.read D)
    (u : Store A b D) : Store A b t.new := by
  obtain ⟨r,l⟩ := ledger_cons.mp (read_ledger h sel w.key.1 u.later)
  have f := w.read.formed o.fit.1
  have s := w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 c.weak w.close
  have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have d := r (crown_public h w.key.1 w.key.2.1 w.key.2.2)
  rw [List.length_append,List.length_singleton,unpack] at d
  constructor
  · refine project_front le_rfl h.active (by simp) f d (.inr w.close) s n ?_
    intro _ a m
    have inc := (forest_prefix pre).trans (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).undo.grow.le
    have y : (t.result A.length).cols.head? = some a := by
      rw [Patch.result,Tree.cols,List.head?_append_of_ne_nil _ w.present];exact m
    obtain ⟨_,e⟩ := first_of m
    exact read_root sel (front_mono u.root inc y (early_head n.2 _ _ e))
  exact project_ledger ⟨g.size.le,g.len,g.active⟩ (by simp) f l w.close s (by simpa using n)

theorem all_store (h : Host A b) (f : Finished A b D L) (e : execute A b D = some L)
    (q : ∀ t ∈ L, Check A b t) (u : Store A b D) (low : ∀ t ∈ L, Low A.length t) :
    ∀ t ∈ L, Store A b t.new := by
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) e)
  intro t m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  induction i with
  | zero =>
    obtain ⟨w,o,n,_⟩ := f.trace.each _ m
    have d : L[0].before = D := by
      cases L with
      | nil => contradiction
      | cons a L => exact first e
    have z := w.read.selection
    rw [d] at z
    exact write_store h w o n (q _ m) (by rw [d]) z u
  | succ i ih =>
    have a := Nat.lt_of_succ_lt k
    have p := List.getElem_mem a
    obtain ⟨w,o,n,_⟩ := f.trace.each _ m
    have z := ord i k
    exact write_store h w o n (q _ m) (by rw [z.1];exact Patch.starts _ _)
      (selection_previous w z.1 z.2 (low _ p)) (ih a p)

theorem actual_costs (h : Host A b) (f : Finished A b D L) (m : t ∈ L) (st : Store A b t.new) :
    Costs A.length t.new (finalBody A.length D L) := by
  obtain ⟨w,o,n,_⟩ := f.trace.each _ m
  have y := (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).undo.grow.le
  obtain ⟨a,U,d,p⟩ := (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).before
  have k : t.result A.length ≤ finalBody A.length D L := by
    rw [← f.trace.stamp m];exact (f.trace.moves.between _).2
  obtain ⟨b',v,r⟩ := first_le (y.trans k) (show t.before.cols.head? = some a by rw [d];rfl)
  obtain ⟨_,e⟩ := first_of v
  have l := early_head f.trace.stop.fit.2 _ _ e
  have high := w.key.2.2.trans_le ((le_first p).trans (first_mono l r))
  have lim := front_mono st.root (f.trace.later m) v l
  rw [budget,max_eq_right high.le] at lim
  exact fun _ _ _ q i pay => ⟨_,v,lim _ _ _ q i pay⟩

end R5Z.HistLocal
