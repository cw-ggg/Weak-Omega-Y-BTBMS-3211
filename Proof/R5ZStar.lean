import R5ZRaise
/-! 从升一片到星号片。两边均只取得本次所需的内部返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B C V : Table} {h : Addr} {q j d k a r z L : ℕ}

/-- 两张不同实表间的失败拉回。复制所得片首段不必仍是源表的首段。 -/
theorem reflect_over (s : A.Slide V q d (k+L+1)) (b : q ≤ a)
    (u : V.Over (a+d) L (k+d)) : A.Over a L k := by
  have ak : a < k := by have := u.start;omega
  have qk := b.trans_lt ak
  have l : q < k+L := by omega
  obtain ⟨B,t,pre,lt⟩ := u.failed
  rw [show k+d+L = k+L+d by omega] at pre lt
  have z : Span A B (push q d ∘ push a L) (k+1) := by
    rw [commute b]
    exact (s.restrict (by omega : k+1 ≤ k+L+1)).join t
      (fun i e => by unfold push; split <;> omega)
  have f : push a L k = k+L := push_right ak.le
  have g : push q d (push a L k) = k+L+d := by rw [f,push_right l.le]
  have m : Span A V (push q d ∘ push a L) k :=
    (z.restrict (Nat.le_succ _)).target pre (fun _ y => (z.strict y).trans_eq g)
  have p := s.cancel_right m (fun _ y => Nat.lt_succ_of_le (((pushMono a L) y).trans_eq f).le)
  obtain ⟨C,e⟩ := move_last p ak
  have r : Span C B (push q d) (push a L k) := by
    apply ((s.restrict (by omega : push a L k ≤ k+L+1)).source
      (by rw [f];exact e.pre)).target pre.symm
    exact fun _ y => (s.strict y).trans_eq g
  have c := e.slide.cancel_point z r (Single.push ak L)
    (by rw [f];exact Single.push l d)
  rw [f] at c
  exact ⟨u.width,ak,C,e.slide,e.pre,(Slide.reflect_lt c s l pre lt).2⟩

theorem Local.copy (m : Local A q) (s : A.Slide V q d (z+1))
    (y : V.n ≤ z+d+1) : Local V (q+d) := by
  intro a L k l u
  have r := u.start
  have p := u.bound_end
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ a)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ k)
  exact m (by omega : q ≤ i) (reflect_over (s.restrict (by omega : v+L+1 ≤ z+1)) (by omega) u)

/-- 将真正落差的前一项与整周期星号片对齐。降峰保留最末号之前的全部列。 -/
theorem star_down {p : B.Peak (q+d) h q} (v : Virtual p V)
    (pre : Same A p.down (q+d+1)) (lt : q < j) (le : j ≤ q+d)
    (s : A.Slide C q d (j+1)) (cc : Same C A (q+d+1)) :
    Same C v.peak.down (j+d+1) := by
  have e : q+d-q = d := by omega
  have u := v.lowered
  conv at u => arg 4; rw [e]
  have f : Same C v.peak.down (q+d+1) := by
    have w := v.peak.down_same
    conv at w => arg 3; rw [push_right p.left.le,e]
    exact cc.trans (pre.trans (v.start.symm.trans (w.symm.restrict (by omega))))
  exact slide_same (s.source (pre.symm.restrict (by omega))) (u.restrict (by omega)) lt.le f

theorem star_compare (w : First A q d j) (o : A.Ordered)
    {p : B.Peak (q+d) h q} (v : Virtual p V) (pre : Same A p.down (q+d+1)) :
    Same V A (j+d) ∧ Dom (col V (j+d)) (col A (j+d)) (j+d) := by
  have t := w.over.start
  have b := (w.within o).2
  have e : q+d-q = d := by omega
  obtain ⟨C,s,u,lt⟩ := w.over.failed
  have f := star_down v pre t (by omega) s (u.restrict (by omega))
  have g := v.peak.down_same
  conv at g => arg 3; rw [push_right p.left.le,e]
  have eq : Same V A (j+d) := (g.symm.restrict b).trans ((f.symm.restrict (by omega)).trans u)
  refine ⟨eq,?_⟩
  have pred := (f.symm.match_col (Nat.lt_succ_self _) _).dom.trans_earlier lt
  rcases b.eq_or_lt with y|y
  · have endPt : j+d = push q (q+d-q) (q+d) := by rw [push_right p.left.le,e,y]
    have z : ∀ i, i = push q (q+d-q) (q+d) → Same V A i →
        Earlier (col v.peak.down i) (col A i) i → Dom (col V i) (col A i) i := by
      rintro _ rfl l h
      rcases l.tri with m|m|m
      · exact m.1
      · exact m.dom
      exact (h.not_ge (v.peak.no_between l.symm o m)).elim
    exact z _ endPt eq pred
  exact (g.symm.match_col y _).dom.trans pred.1

end R5Z.Failure
