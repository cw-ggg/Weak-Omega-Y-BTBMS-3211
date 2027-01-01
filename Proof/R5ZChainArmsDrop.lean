import R5ZChainArmsLadder

/-! 从复制后截尾得原生单次降峰，同时保留计数不增或严格下降。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
variable {A B : Table} {h g : Addr} {a x i j t : ℕ} {F : Table → Count → Prop} {p : Count}

theorem Counting.take (c : Counting F) (b : F A p) (l : 4 ≤ x) (v : x ≤ A.n) :
    ∃ s, F (A.take x) s ∧ ∀ ⦃u i j⦄, 4 ≤ i → j < x → RecordEdge A u i j → NeedLE u (s u i j) (p u i j) := by
  induction A using (R5Series.wf 4).induction generalizing p with
  | h A ih =>
    rcases v.eq_or_lt with d|d
    · rw [take_long d.ge];exact ⟨p,b,fun ⦃_ _ _⦄ _ _ _ _ _ _ => le_rfl⟩
    have y : A.n = A.n-1+1 := by omega
    obtain ⟨s,u,m⟩ := c.trim b y (by omega)
    obtain ⟨r,f,k⟩ := ih _ (.take y (by omega)) u (by rw [take_n];omega)
    rw [take_take _ (by omega : x ≤ A.n-1)] at f
    refine ⟨r,f,?_⟩
    intro g i j a d o e t w
    exact (k a d (o.same (take_same _ _) (by omega)) e t w).trans (m a (by omega) o e t w)

theorem down_same (q : A.Peak x h a) : (term q 1).Same q.down (x+1) := by
  have := q.left
  exact ((take_same _ _).restrict (by rw [border,one_mul];omega)).trans (tiles q 1).start

theorem down_size (q : A.Peak x h a) : x+1 ≤ (term q 1).n := by
  have := q.left;rw [term_n,border,one_mul];omega

theorem Layer.drop (o : Layer A) (q : A.Peak x h a) (l : 4 ≤ a) : Layer q.down := by
  rw [← take_eq (down_same q) (down_size q) q.down_n];exact (o.copy q l 1).trim _

theorem Counting.drop (c : Counting F) (z : F A p) (y : A.n = x+1) (q : A.Peak x h a) (l : 4 ≤ a) :
    ∃ s, F q.down s ∧
      (∀ ⦃u i⦄, a < i → RecordEdge A u i x → RecordEdge q.down u i x → NeedLE u (s u i x) (p u i x)) ∧
      ∀ ⦃u⦄, RecordEdge q.down u a x → NeedLT u h (s u a x) (p h a x) := by
  obtain ⟨r,f,t⟩ := c.step z y q l 0
  have := q.left
  obtain ⟨s,b,e⟩ := c.take f (by omega) (down_size q)
  rw [take_eq (down_same q) (down_size q) q.down_n] at b
  have see {u i} (v : RecordEdge q.down u i x) : stays q 1 0 u i x := by
    rw [stays,push0,Addr.map_id];exact v.same (down_same q) (Nat.lt_succ_self _)
  refine ⟨s,b,?_,?_⟩
  · intro u i m a' b' w t' g
    have o := (t.lower (Nat.zero_lt_succ _) m a' (late q b' m).2 (see b')).2
    rw [destCount,push0,Addr.map_id] at o
    exact (e (l.trans m.le) (Nat.lt_succ_self _) (b'.same (down_same q) (Nat.lt_succ_self _)) _ _ g).trans (o w t' g)
  intro u b' v i j g h'
  have o := t.root (Nat.zero_lt_succ _) b' (down_right q b'.toDirect le_rfl).2 (see b')
  rw [destCount,push0,Addr.map_id] at o
  exact (e l (Nat.lt_succ_self _) (b'.same (down_same q) (Nat.lt_succ_self _)) _ _ g).trans_lt (o v i j g h')
end R5ZChainArms
