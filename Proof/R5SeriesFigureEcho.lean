import R5SeriesFigureTail

/-! 单头指向紧邻前列时，弱侧展开即把前数再复制任意多次。 -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace R5Series.Figure.Nest.Floor
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr Expr)
open OneY.Normalization (push)
open Grid (Stamp)
variable {A B : Table} {x i j k m n : ℕ} {h : Addr} {s t : Expr}

theorem copies (p : A.Peak (x+1) G x) (l : x ≤ i) (w : i < x+1+n) :
    Twin A (term p n) x i := by
  refine ⟨(term_pre p n).symm.restrict (Nat.le_succ _),?_⟩
  intro g a
  rcases l.eq_or_lt with rfl|l
  · exact (term_pre p n (Nat.lt_succ_self _)).symm
  have y : i < border (x+1) x n := by rw [border,Nat.add_sub_cancel_left,Nat.mul_one];exact w
  rw [term,take_bit,and_iff_right y]
  have b := (tiles p n).block (i-(x+1)) (by omega)
  have e : push x ((i-(x+1))*(x+1-x)) (x+1) = i := by
    rw [push_right (Nat.le_succ _),Nat.add_sub_cancel_left,Nat.mul_one];omega
  rw [← e]
  rcases lt_or_ge a x with u|u
  · exact ((b.early (Nat.lt_succ_self _) u).trans (p.left_iff u)).symm
  apply iff_of_false (fun r => u.not_gt (lt r))
  intro z
  obtain ⟨a,s,o⟩ := Span.push_range (Nat.lt_succ_self x) (lt z)
  obtain ⟨_,h,w,_⟩ := b.back (Nat.lt_succ_self _) s o z
  have a' : x ≤ a := le_of_not_gt fun v => (u.trans o.cap).not_gt ((push_left v).trans_lt v)
  exact ((p.right_iff a').mp w).2.not_ge (minG ((p.right_iff a').mp w).1)

theorem echo (p : A.Peak (x+1) G x) (l : 0 < x) (e : code s = A.take (x+1))
    (t : ℕ → Expr) (f : ∀ n, code (t n) = term p n) (n : ℕ) :
    (t n).val = s.val ++ List.replicate n (s.val.getLast?.getD 0) := by
  have w : len s = x+1 := by rw [← code_n,e,take_n];have := p.bound;omega
  have d (i : ℕ) : len (t i) = x+1+i := by
    rw [← code_n,f,term_n,border,Nat.add_sub_cancel_left,Nat.mul_one]
  induction n with
  | zero =>
    have g := f 0
    rw [term_zero,← e] at g
    rw [code_injective g,List.replicate_zero,List.append_nil]
  | succ n ih =>
    have v : 0 < len (t n) := by rw [d];omega
    have a : (code (t (n+1))).Same (code (t n)) (len (t n)) := by
      rw [f,f,d,← term_head p n,border,Nat.add_sub_cancel_left,Nat.mul_one]
      exact (take_same _ _).symm
    obtain ⟨k,b⟩ := snoc_repr (code_order _) v (by rw [code_n,d,d];omega) a
    have z := copies (n:=n+1) (i:=x+1+n) p (by omega) (by omega)
    obtain ⟨c,u,m,r,rfl⟩ := Digit.Adjacent.split w l
    have q : Twin (code (snoc c u m)) (code (snoc (t n) v k)) (len c) (len (t n)) := by
      rw [r,d,e,← b,f]
      exact ⟨((take_same _ _).restrict (Nat.le_succ _)).trans z.before,
        (take_same _ _ (Nat.lt_succ_self _)).trans z.last⟩
    obtain rfl := twin_last u v (by rw [r,d];omega) _ _ q
    rw [code_injective b]
    change (t n).val ++ [m+1] = _
    rw [ih,List.replicate_succ',List.append_assoc]
    simp [snoc]

end R5Series.Figure.Nest.Floor
