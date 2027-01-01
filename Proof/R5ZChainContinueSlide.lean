import R5ZChainContinueHead

/-! 复制整段时，同输入的旧宿主在同份内仍有相同输入，闭内容的局部权不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment
open OneY.Normalization (push)
variable {T V : Table} {d k a i j n m x : ℕ} {s : List ℕ} {g : Addr}

theorem carry_twin (v : T.Slide V k d n) (l : k < i) (b : i < n) (c : j < n)
    (e : col T i = col T j) (h : V g x (push k d i)) : V g x (push k d j) := by
  obtain ⟨t,p,u⟩ := Span.push_range l (Table.lt h)
  obtain ⟨r,y,f,z⟩ := v.back b p u h
  change col T i y t at f;rw [e] at f
  have w := v.carry c f
  rcases r with ⟨rfl,o⟩|r
  · exact Table.lower w o z
  exact Table.trans r w z

theorem twin (v : T.Slide V k d n) (l : k < i) (r : k < j) (b : i < n) (c : j < n)
    (e : col T i = col T j) : col V (push k d i) = col V (push k d j) := by
  apply column_eq;intro g x
  exact ⟨carry_twin v l b c e,carry_twin v r c b e.symm⟩

theorem closed_move (v : T.Slide V k d T.n) (l : 0 < k) (h : k ≤ a)
    (size : V.n = T.n+d) (c : R5ZChain.HZY.Segment.Closed T a) : R5ZChain.HZY.Segment.Closed V (a+d) := by
  constructor
  · intro g i j y b z
    have u := Table.bound z
    have m : push k d (j-d) = j := by rw [push_right (by omega)];omega
    rw [← m] at z
    obtain ⟨r,p,t⟩ := Span.push_range (by omega : k < j-d) (Table.lt z)
    obtain ⟨_,f,w,e⟩ := v.back (by omega) p t z
    have q : r < a+1 := by
      by_contra! o
      have a' := t.low (show a < r by omega);rw [push_right h] at a';omega
    obtain rfl := (c.low q (by omega) w).1
    rw [map_left (valid w) (show G.size ≤ k from l)] at e
    exact ⟨e.antisymm (minG z),Nat.one_pos⟩
  intro j r b
  have m := c.linked (by omega : a < j-d) (by omega)
  have z := v.carry (by omega) m
  rw [map_left (valid m) (show G.size ≤ k from l),push_right h,push_right (by omega),
    Nat.sub_add_cancel (by omega)] at z
  exact z

theorem rebase {A B : Table} (o : RowStack A m T s) (q : Valid T s)
    (e : m < T.n → col A m = col B m) : RowStack B m T s := by
  induction o with
  | empty w => exact .empty w
  | add f g _ ih =>
    cases q;rename_i _ w _ t
    exact .add f (g.trans (e (f.trans_lt w))) (ih t (fun _ => e (f.trans_lt w)))

theorem stack_move (v : T.Slide V k d T.n) (l : 0 < k) (h : k < m) (size : V.n = T.n+d)
    (o : RowStack T m T s) (q : Valid T s) : RowStack V (m+d) V (s.map (·+d)) ∧
    Valid V (s.map (·+d)) ∧ cost V (s.map (·+d)) = cost T s := by
  induction s generalizing T V with
  | nil => cases o;exact ⟨.empty (by omega),.nil,rfl⟩
  | cons a s ih =>
    cases q;rename_i p f c b
    cases o;rename_i y z r
    have cc := closed_move v l (h.le.trans y) size c
    have u : (V.take (a+d)).n = (T.take a).n+d := by rw [take_n,take_n];omega
    have vv : (T.take a).Slide (V.take (a+d)) k d (T.take a).n := by
      rw [take_n,min_eq_left f.le]
      exact ((v.restrict f.le).source (take_same _ _)).target (take_same _ _).symm
        (fun j t => (v.strict t).trans_eq (push_right (h.le.trans y)))
    have r' := rebase (B:=T.take a) r b (fun t => ((take_same T a).colEq (lt_min_iff.mp t).1).symm)
    obtain ⟨o',b',e'⟩ := ih vv u r' b
    have eq := twin v (h.trans_le y) h f (y.trans_lt f) z
    rw [push_right (h.le.trans y),push_right h.le] at eq
    rw [List.map_cons,cost_cons,cost_cons]
    refine ⟨.add (by omega) eq ?_,.cons (by omega) (by omega) cc b',?_⟩
    · exact rebase o' b' (fun t => (take_same V (a+d)).colEq (lt_min_iff.mp t).1)
    rw [e',mass,mass,show a+d+1 = a+1+d by omega,
      ← R5Series.Gate.move_rank v size (by omega : k ≤ a+1) l c.low
        (by rw [show a+1+d = a+d+1 by omega];exact cc.low)]
end R5ZChainContinue
