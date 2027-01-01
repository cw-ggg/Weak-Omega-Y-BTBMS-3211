import R5ZStar
import ScalePeriod
import R5ZOYSignal
/-! §10.6 在真正的两份原生整数词上比较星号片和原文。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr take)
variable {s t : Expr} {q d j x : ℕ}

theorem first_digit (l : 0 < x) (y : x < len s) (z : x < len t)
    (p : (code t).Same (code s) x)
    (b : Dom (col (code t) x) (col (code s) x) x) :
    t.val.take x = s.val.take x ∧ t.val[x] ≤ s.val[x] := by
  have a : take t x = take s x := by
    apply code_injective
    rw [code_take,code_take]
    exact p.cuts (by rw [code_n];omega) (by rw [code_n];omega)
  have ft : len (take t (x+1)) = x+1 := List.length_take.trans (min_eq_left z)
  have fs : len (take s (x+1)) = x+1 := List.length_take.trans (min_eq_left y)
  have g : len (take s x) = x := List.length_take.trans (min_eq_left y.le)
  have r : 0 < len (take s x) := by omega
  have u : take t (x+1) = snoc (take s x) r (t.val[x]-1) := by
    obtain ⟨m,e⟩ := split_word ft
    have e' : t.val.take (x+1) = (t.val.take (x+1)).take x ++ [m+1] := e
    rw [List.take_take,min_eq_left (by omega : x ≤ x+1),List.take_succ_eq_append_getElem z] at e'
    have h := (List.cons.inj (List.append_cancel_left e')).1
    apply Subtype.ext
    change t.val.take (x+1) = s.val.take x ++ [t.val[x]-1+1]
    rw [List.take_succ_eq_append_getElem z,show t.val.take x = s.val.take x from congrArg Subtype.val a,
      Nat.sub_add_cancel (by omega)]
  obtain ⟨m,e⟩ := split_word fs
  have e' : s.val.take (x+1) = (s.val.take (x+1)).take x ++ [m+1] := e
  rw [List.take_take,min_eq_left (by omega : x ≤ x+1)] at e'
  have v : take s (x+1) = snoc (take s x) r m := Subtype.ext e'
  have f : t.val[x]-1 ≤ m := by
    rw [← OY.snoc_le (w:=r),← u,← v,g,code_take,code_take]
    exact ((take_same _ _).match_col (Nat.lt_succ_self _) _).dom.trans
      (b.trans ((take_same _ _).symm.match_col (Nat.lt_succ_self _) _).dom)
  rw [List.take_succ_eq_append_getElem y] at e'
  have h := (List.cons.inj (List.append_cancel_left e')).1
  exact ⟨congrArg Subtype.val a,by omega⟩

/-- 见证为完整的 `Y⁺`、星号词 `v`。数字首差保留于所挑出的 `X`，允许相等。 -/
theorem star_word (w : First (code s) q d j) :
    let z := q+d
    let X := j+d
    ∃ (t v : Expr) (m : ℕ), s.val.take (z+1) = s.val.take z ++ [m+1] ∧
      t.val = s.val.take z ++ [m+2] ∧ Local (code t) q ∧
      len v = z+d+1 ∧ Local (code v) z ∧ (code t).Slide (code v) q d (z+1) ∧
      v.val.take X = s.val.take X ∧
      ∃ b c : ℕ, v.val[X]? = some b ∧ s.val[X]? = some c ∧ b ≤ c := by
  obtain ⟨t,m,low,up,lt,h,p,b⟩ := raise_word w
  obtain ⟨V,f,g⟩ := p.virtual_exists
  obtain ⟨v,rfl⟩ := (g (code_order t)).represent
  have e : q+d-q = d := by omega
  have r := f.width
  rw [e,code_n] at r
  have k := f.packed
  rw [e] at k
  have a : j+d < len s := by rw [← code_n];exact w.over.bound_end
  have u : j+d < len v := (w.within (code_order _)).2.trans_lt (by omega)
  obtain ⟨y,l⟩ := star_compare w (code_order s) f b
  have h := w.over.width
  obtain ⟨i,c⟩ := first_digit (by omega) a u y l
  exact ⟨t,v,m,low,up,lt,r,lt.copy k (by rw [code_n,r]),k,i,
    v.val[j+d],s.val[j+d],List.getElem?_eq_getElem u,List.getElem?_eq_getElem a,c⟩

end R5Z.Failure
