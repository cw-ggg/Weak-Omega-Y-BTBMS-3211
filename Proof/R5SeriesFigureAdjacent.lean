import R5SeriesFigurePlus

/-! 末列的最高峰为 G 且指向紧邻前列时，末数恰比前数大一。 -/
set_option autoImplicit false
namespace R5Series.Figure.Digit
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr)

namespace Adjacent

variable {s : Expr} {x : ℕ}

theorem split (w : len s = x+1) (h : 0 < x) :
    ∃ (t : Expr) (r : 0 < len t) (m : ℕ), len t = x ∧ s = snoc t r m := by
  let t := OmegaY.Expansion.Dynamics.take s x
  have e : len t = x := by
    change (s.val.take x).length = x
    rw [List.length_take,show s.val.length = x+1 from w,min_eq_left (by omega)]
  obtain ⟨m,a⟩ := split_word w
  exact ⟨t,by omega,m,e,Subtype.ext a⟩

/-- 降一后若末列与前列入边相同，前数就是降一后的末数。 -/
theorem value (w : len s = x+1) (r : 0 < len s) (n : ℕ)
    (h : ∀ {g i}, (code s) g i x ↔ (code (snoc s r n)) g i (len s)) :
    s.val[x]? = some (n+1) := by
  rcases (Nat.zero_le x).eq_or_lt with a|a
  · subst x
    cases n with
    | zero =>
      rcases s.property with b|⟨_,b,_⟩
      · simp [len,b] at w
      rw [b];rfl
    | succ n =>
      obtain ⟨_,_,p,_⟩ := snoc_down r n
      exact (Nat.not_lt_zero _ (lt (h.mpr p.bit))).elim
  obtain ⟨t,u,m,rfl,rfl⟩ := split w a
  have l : len t ≤ len (snoc t u m) := by rw [snoc_len];omega
  have e := twin_last u r l m n ⟨(snoc_pre r n).symm.restrict l,h⟩
  rw [← e]
  exact List.getElem?_concat_length

end Adjacent

theorem adjacent {s : Expr} {x : ℕ} (w : len s = x+1+1) (p : (code s).Peak (x+1) G x) :
    s.val[x+1]? = (s.val[x]?).map (·+1) := by
  obtain ⟨t,r,n,e,rfl⟩ := Adjacent.split w (Nat.succ_pos _)
  rw [← e] at p ⊢
  cases n with
  | zero => exact (snoc_blank r p.bit).elim
  | succ n =>
    obtain ⟨g,i,q,d⟩ := snoc_down r n
    obtain ⟨rfl,rfl⟩ := p.unique q
    have v := Adjacent.value e r n (by
      intro h j
      rw [← d]
      rcases lt_or_ge j x with l|l
      · rw [p.left_iff l,snoc_pre r (n+1) p.left]
      constructor
      · exact fun b => (l.not_gt (lt b)).elim
      intro b
      have k := lt b
      obtain rfl : j = x := by omega
      exact ((minG b).not_gt (p.edge_iff.mp b).2).elim)
    change (t.val ++ [n+1+1])[t.val.length]? = ((t.val ++ [n+1+1])[x]?).map (·+1)
    rw [List.getElem?_concat_length,List.getElem?_append_left p.left,v];rfl

end R5Series.Figure.Digit
