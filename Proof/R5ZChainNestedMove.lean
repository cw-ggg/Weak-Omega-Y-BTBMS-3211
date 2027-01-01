import R5ZChainNestedCompare

/-! 用逐行反映与插入区间的比较证明搬运不增，控制下方的同标记内行给出严格下降。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}
variable {q : A.Peak x h a} {m : ℕ}

theorem carry (o : Good A) (size : A.n = x+1) (d : 4 ≤ a) (q : A.Peak x h a)
    (e : k ≤ n) (w : j ≤ x) (l : 4 ≤ r) (f : j = x → I r t < h)
    (b : a ≤ t → RecordEdge A (I r t) i j) :
    scan (term q n) (mv x a k r) (mv x a k j) (mv x a k t+1) ≤ scan A r j (t+1) := by
  have s := tiles q n
  have rows (u) (y : u ≤ t) (p : Row (term q n) (mv x a k r) (mv x a k j) (mv x a k u)) : Row A r j u := by
    apply mapped_row s e w _ (take_bit.mp p).2
    intro z
    rcases y.eq_or_lt with rfl|y
    · exact f z
    exact (Addr.tip_left _ y 0 0).trans (f z)
  refine compare_push (a:=a) (k*(x-a)) rows ?_ ?_
  · intro u y p;exact mapped_mark o size d q e w l (Table.lt (row_up (rows u y p)))
  intro at' z v u p
  have y := (take_bit.mp p).2
  obtain ⟨b',c⟩ := gap_prev o s e l v u at' w y (b at')
  refine ⟨b',c,?_⟩
  rintro ⟨i,t',g,v'⟩
  exact gap_unmarked o d s e l v u (Table.lt b').le w y ⟨i,(take_bit.mp t').2,g,(take_bit.mp v').2⟩

theorem tip_index (l : I r t < I r u) : t < u := by
  rcases lt_trichotomy t u with y|rfl|y
  · exact y
  · exact (lt_irrefl _ l).elim
  exact (l.asymm (Addr.tip_left _ y _ _)).elim

theorem nested (o : Good A) (size : A.n = x+1) (q : A.Peak x h a) (d : 4 ≤ a) (n : ℕ) :
    Nested q n (price A) (price (term q n)) := by
  constructor
  · intro g i j k e y w b _ r t eq
    subst g
    exact digits_lt.monotone (carry o size d q e w.le (row_ge o.layer b.bit (y.trans (Table.lt b.bit).le))
      (fun z => (w.ne z).elim) (fun _ => b))
  · intro g i k e y b v _
    constructor
    · intro r t u eq eq'
      subst g h
      exact digits_lt (scan_lt (Table.root q.bit) (tip_index v))
    intro r t eq
    subst g
    exact digits_lt.monotone (carry o size d q e.le le_rfl (row_ge o.layer b.bit (d.trans q.left.le))
      (fun _ => v) (fun _ => b))
  intro g k e b v _ r t u eq eq'
  subst g h
  have z := ((q.right_iff le_rfl).mp b.bit).1
  have ta := (tip_index v).trans_le (show u ≤ a from q.root_le)
  exact digits_lt ((carry (i:=a) o size d q e.le le_rfl (row_ge o.layer z (d.trans q.left.le))
    (fun _ => v) (fun f => (ta.not_ge f).elim)).trans_lt (scan_lt (Table.root q.bit) (tip_index v)))
end R5ZChainNested
