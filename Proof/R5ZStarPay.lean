import R5ZPayWord
/-! (10.9) 在原生每行的真实付款父字上同时成立。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
variable {A B V : Table} {q d j : ℕ} {H g : Addr}

theorem source_payment (p : B.Peak (q+d) H q) (t : A.Same p.down (q+d+1))
    (e : A g q (q+d)) : body A q < body B q := by
  have s := (t.restrict (Nat.le_succ _)).trans p.down_same
  obtain ⟨L,R,a,b,_,_,v⟩ := Raised.compare p t
  apply body_strict s ⟨_,e⟩ ⟨_,p.bit⟩
  rwa [parents_eq a,parents_eq b]

theorem star_strict (w : First A q d j) {p : B.Peak (q+d) H q} (v : Virtual p V)
    (pre : A.Same p.down (q+d+1)) (t : j < q+d) :
    Earlier (col V (j+d)) (col A (j+d)) (j+d) := by
  obtain ⟨C,s,u,lt⟩ := w.over.failed
  have a := w.over.start
  have f := star_down v pre a t.le s (u.restrict (by omega))
  have b := v.peak.down_same
  conv at b => arg 3; rw [push_right p.left.le,show q+d-q = d by omega]
  rw [← b.colEq (by omega : j+d < q+d+d),← f.colEq (Nat.lt_succ_self _)]
  exact lt

theorem target_payment (w : First A q d j) (o : A.Ordered) {p : B.Peak (q+d) H q}
    (v : Virtual p V) (pre : A.Same p.down (q+d+1)) (e : A g q (q+d)) :
    body V (q+d) ≤ body A (q+d) ∧
    (j < q+d → body V (q+d) < body A (q+d)) := by
  have t := w.over.start
  have a := (w.within o).2
  have x := w.branch o ⟨g,e⟩
  have b : V.BelowCol (q+d) (j+d) := by
    have u := v.packed
    rw [show q+d-q = d by omega] at u
    apply (below_shift u t (by omega)).mpr
    rcases lt_or_eq_of_le (by omega : j ≤ q+d) with l|l
    · obtain ⟨h,y⟩ := OY.interval o (.inr (show A.BelowCol q (q+d) from ⟨_,e⟩)) t l.le
      exact ⟨h,((pre.restrict (Nat.le_succ _)).trans p.down_same l).mp y⟩
    rw [l]; exact ⟨_,p.bit⟩
  obtain ⟨s,k⟩ := star_compare w o v pre
  have strict := fun l => body_strict s b x (parents_lt s (star_strict w v pre l))
  refine ⟨?_,strict⟩
  rcases lt_or_eq_of_le (by omega : j ≤ q+d) with l|l
  · exact (strict l).le
  exact body_weak s b x k (by rw [v.width];omega)

/-- 见证取同一份升一词及同一份星号词。保留整棵后体，移号时列内新增实行由
    `CopyAt.extra` 指定原父，绝不假设两个不同名表上的父字长度相等。 -/
theorem star_payment {s : Expr} (w : First (code s) q d j) (e : code s g q (q+d)) :
    let z := q+d
    ∃ (u v : Expr) (m : ℕ), s.val.take (z+1) = s.val.take z ++ [m+1] ∧
      u.val = s.val.take z ++ [m+2] ∧ Local (code u) q ∧
      len v = z+d+1 ∧ Local (code v) z ∧ (code u).Slide (code v) q d (z+1) ∧
      body (code v) z = (sites (code u) q (z+1)).map (fun i => parents (code v) (i+d)) ∧
      (∀ i ∈ sites (code u) q (code u).n, CopyAt (code u) (code v) q d i) ∧
      body (code s) q < body (code u) q ∧ body (code v) z ≤ body (code s) z ∧
      (j < z → body (code v) z < body (code s) z) := by
  obtain ⟨u,m,a,b,l,H,p,t⟩ := raise_word w
  obtain ⟨V,f,g⟩ := p.virtual_exists
  obtain ⟨v,rfl⟩ := (g (code_order u)).represent
  have e' : q+d-q = d := by omega
  have c := f.width
  have k := f.packed
  rw [e',code_n] at c
  rw [e'] at k
  have y : (code u).n = q+d+1 := by
    have z := Table.bound e
    rw [code_n] at z ⊢
    change q+d < s.val.length at z
    change u.val.length = _
    rw [b,List.length_append,List.length_singleton,List.length_take];omega
  obtain ⟨r,s'⟩ := body_copy k y (by rw [code_n,c];omega)
  exact ⟨u,v,m,a,b,l,c,l.copy k (by rw [code_n,c]),k,r,s',source_payment p t e,
    target_payment w (code_order _) f t e⟩

end R5Z.Failure
