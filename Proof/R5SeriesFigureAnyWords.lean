import R5SeriesFigureAnyGap

/-! 全体双裸头后缀在两种原始记号上的独立刻画。 -/
set_option autoImplicit false
set_option maxHeartbeats 840000
namespace R5Series.Figure.All
open BTBMS (Forest)
open R5Translator (EqualRank doubles)
variable {K i N n : ℕ} {p q : Data} {s : List ℕ} {x : Forest}

theorem step_check (s : List ℕ) (a : Good K p) (l : 3 ≤ i) :
    checkY s i p.2 = true ↔ s.take (i+2) = p.1.take (i+2) := by
  have h : decode (Project.cutB p.2 i) = p.1.take (i+2) := decode_eq (a.pre l)
  rw [checkY,decide_eq_true_eq,h]

theorem reachY (a : Word K s) (w : s.length = N+2) (t : State K N i p)
    (e : s.take (i+2) = p.1.take (i+2)) (l : s ≤ p.1) (v : cost N i p ≤ n) :
    ∃ x, scan (checkY s) N n i p.2 = some x ∧ Good K (s,x) := by
  by_cases d : i = N
  · subst i
    have h : p.1.length = N+2 := by rw [t.good.len,t.len]
    rw [List.take_of_length_le w.le,List.take_of_length_le h.le] at e
    exact ⟨_,done _ _ _ _,e.symm ▸ t.good⟩
  have u := t.bound.lt_of_ne d
  induction n generalizing p i with
  | zero => have := t.forward u;omega
  | succ n ih =>
    rw [step,if_neg d]
    have k := step_check s t.good (t.advance u).pos
    split
    · next h =>
      rcases (show i+1 ≤ N from u).eq_or_lt with f|f
      · have b := k.mp h
        have q : p.1.length = N+2 := by rw [t.good.len,t.len]
        rw [f,List.take_of_length_le w.le,List.take_of_length_le q.le] at b
        rw [f];exact ⟨_,done _ _ _ _,b.symm ▸ t.good⟩
      exact ih (t.advance u) (k.mp h) l (Nat.le_of_lt_succ ((t.forward u).trans_le v)) f.ne f
    next h =>
      have miss : s.take (i+2+1) ≠ p.1.take (i+2+1) := mt k.mpr h
      obtain ⟨g,b⟩ := stepY a w (t.here u) e l miss
      rw [if_pos g]
      obtain ⟨q,r,_⟩ := (t.here u).next g
      have t' := (q.good.pre t.pos).of_cols (t.good.pre t.pos) (by rw [cols_cut,cols_cut,r])
      exact ih (t.back u g) (e.trans (congrArg Prod.fst t').symm) b
        (Nat.le_of_lt_succ ((t.down u g).trans_le v)) d u

theorem Word.generate (a : Word K s) : ∃ x, Good K (s,x) := by
  have l := a.wide
  have w : s.length = s.length-2+2 := by omega
  have t := State.start K (show 3 ≤ s.length-2 by omega)
  obtain ⟨x,_,b⟩ := reachY a w t (a.head.trans (word t.good).head.symm) (a.bound w) t.start_cost
  exact ⟨x,b⟩

theorem weak_iff (s : List ℕ) (K : ℕ) : Word K s ↔ ∃ x, Good K (s,x) :=
  ⟨Word.generate,fun ⟨_,a⟩ => word a⟩

theorem exact_Y (s : List ℕ) : (∃ x, toOrdinary s = some x) ↔ ∃ K, Word K s := by
  simp only [graph,weak_iff];exact exists_comm

theorem paired_iff (s : List ℕ) (x : Forest) :
    doubles.toOrdinary s = some x ↔ ∃ K, Word K s ∧ Double K x ∧ EqualRank s x := by
  rw [show doubles.toOrdinary = toOrdinary from rfl,graph]
  constructor
  · rintro ⟨K,a⟩;exact ⟨_,word a,double a,a.rank⟩
  rintro ⟨K,a,_,e⟩
  obtain ⟨z,g⟩ := a.generate
  have eq : z = x := (g.rank.identify e).mp rfl
  rw [← eq];exact ⟨_,g⟩

theorem word_result (a : Word K s) : ∃ x, Double K x ∧ doubles.toOrdinary s = some x ∧
    doubles.toWeak x = some s ∧ EqualRank s x := by
  obtain ⟨x,b⟩ := a.generate
  exact ⟨x,double b,pair b⟩

theorem double_result (a : Double K x) : Word K (decode x) ∧ doubles.toOrdinary (decode x) = some x ∧
    doubles.toWeak x = some (decode x) ∧ EqualRank (decode x) x := ⟨word a.generate,pair a.generate⟩

end R5Series.Figure.All
