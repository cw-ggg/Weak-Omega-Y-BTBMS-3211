import R5SeriesFigureDifference

/-! 局部底行峰与一次降一的原始数值。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Series.Figure.Affine
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr)
open Digit.Adjacent (split)
variable {s t : Expr} {d x a i : ℕ} {h : Addr}

def num (s : List ℕ) (i : ℕ) := s[i]?.getD 0

theorem num_take (s : List ℕ) (l : i < x) : num (s.take x) i = num s i := by
  rw [num,num,List.getElem?_take_of_lt l]

theorem reduce (v : len s = x+1) (p : (code s).Peak x h a) :
    ∃ t : Expr, len t = x+1 ∧ code t = p.down ∧ (∀ i, i < x → num t.val i = num s.val i) ∧
      num s.val x = num t.val x+1 := by
  obtain ⟨u,r,n,l,rfl⟩ := split v (Nat.zero_le a |>.trans_lt p.left)
  subst x
  cases n with
  | zero => exact (snoc_blank r p.bit).elim
  | succ n =>
    obtain ⟨_,_,q,b⟩ := snoc_down r n
    obtain ⟨rfl,rfl⟩ := p.unique q
    refine ⟨snoc u r n,snoc_len _ _ _,b.symm,?_,?_⟩
    · intro j w
      change (u.val ++ [n+1])[j]?.getD 0 = (u.val ++ [n+1+1])[j]?.getD 0
      rw [List.getElem?_append_left w,List.getElem?_append_left w]
    change (u.val ++ [n+1+1])[u.val.length]?.getD 0 = (u.val ++ [n+1])[u.val.length]?.getD 0+1
    rw [List.getElem?_concat_length,List.getElem?_concat_length];rfl

theorem twin (u : len s = d+1) (v : len t = x+1) (k : 0 < d) (h : d ≤ x)
    (a : Twin (code s) (code t) d x) : num s.val d = num t.val x := by
  obtain ⟨s',r,m,l,rfl⟩ := split u k
  obtain ⟨t',z,n,b,rfl⟩ := split v (by omega)
  subst d x
  have f := twin_last r z h m n a
  change (s'.val ++ [m+1])[s'.val.length]?.getD 0 = (t'.val ++ [n+1])[t'.val.length]?.getD 0
  rw [List.getElem?_concat_length,List.getElem?_concat_length,f]

theorem base (v : len s = x+1) (k : 0 < d) (p : (code s).Peak x G d) :
    num s.val x = num s.val d+1 := by
  obtain ⟨t,w,y,b,m⟩ := reduce v p
  let s' := OmegaY.Expansion.Dynamics.take s (d+1)
  have l := p.left
  have z : len s' = d+1 := by
    change (s.val.take (d+1)).length = _
    rw [List.length_take];unfold len at v;omega
  have r : Twin (code s') (code t) d x := by
    rw [y];unfold s';rw [code_take]
    refine ⟨((take_same _ _).restrict (by omega)).trans (p.down_same.symm.restrict l.le),?_⟩
    intro h i
    rw [take_same _ _ (Nat.lt_succ_self d)]
    rcases lt_or_ge i d with a|a
    · rw [p.left_iff a]
    exact iff_of_false (fun e => a.not_gt (lt e)) (fun e => (minG e).not_gt ((p.right_iff a).mp e).2)
  have e := twin z w k l.le r
  rw [m,← e];exact congrArg Nat.succ (num_take _ (Nat.lt_succ_self _))

end R5Series.Figure.Affine
