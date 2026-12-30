import R5SeriesFigureAnyWeak

/-! 每个原始数只需与左边最近的严格较小数比较。差值一恰好排除中间的单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open Affine (num num_take)
variable {s t : List ℕ} {p q : Data} {K j i n m r N : ℕ}

theorem Bare.no_gap (a : Bare K i r p) : ¬ Gap p.1 (i+2) := by
  have z := a.size
  obtain ⟨y,x,cs,rfl,rfl,w,_⟩ := a
  change ¬ Gap y.val.val (cs.length+2)
  have u : len y.val = cs.length+2+1 := z
  have d := Affine.base u (by omega : 0 < r+2) w.peak
  rintro ⟨i,l,b,h⟩
  rcases lt_trichotomy i (r+2) with k|rfl|k
  · have := h _ k w.peak.left;omega
  · omega
  have e := wall (s:=y.val) (by omega : cs.length+2 < len y.val) (by omega : 0 < i) l
    (by intro g a v
        have t : board y g a (cs.length+2) := v
        have eq := (w.peak.high t).1.antisymm (minG t)
        exact ((w.peak.high t).2 eq).trans_lt k)
  omega

theorem gap_transfer (e : s.take (i+1) = t.take (i+1)) (a : Gap s i) : Gap t i := by
  have v (j : ℕ) (h : j ≤ i) : num s j = num t j := by
    rw [← num_take _ (by omega : j < i+1),e,num_take _ (by omega)]
  obtain ⟨r,l,b,f⟩ := a
  refine ⟨r,l,by rw [← v r l.le,← v i le_rfl];exact b,?_⟩
  intro k u w
  rw [← v i le_rfl,← v k w.le];exact f k u w

theorem take_digit (a : i < s.length) : s.take (i+1) = s.take i ++ [num s i] := by
  rw [List.take_succ_eq_append_getElem a,num,List.getElem?_eq_getElem a];rfl

theorem lesser (w : i < s.length) (v : i < t.length) (u : s.take i = t.take i)
    (h : num s i < num t i) : s < t := by
  rw [num,num,List.getElem?_eq_getElem w,List.getElem?_eq_getElem v,Option.getD_some,Option.getD_some] at h
  have e := List.take_append_drop i s
  have g := List.take_append_drop i t
  rw [List.drop_eq_getElem_cons w,u] at e
  rw [List.drop_eq_getElem_cons v] at g
  conv => lhs; rw [← e]
  conv => rhs; rw [← g]
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel h) _)

theorem deficit (w : i < s.length) (v : i < t.length) (u : s.take i = t.take i)
    (h : s ≤ t) (k : s.take (i+1) ≠ t.take (i+1)) : num s i < num t i := by
  refine (le_of_not_gt (fun b => h.not_gt (lesser v w u.symm b))).lt_of_ne (fun a => k ?_)
  rw [take_digit w,take_digit v,u,a]

theorem stepY (a : Word K s) (w : s.length = N+2) (t : Here K N i p)
    (e : s.take (i+2) = p.1.take (i+2)) (l : s ≤ p.1)
    (h : s.take (i+2+1) ≠ p.1.take (i+2+1)) :
    0 < first p.2 i ∧ s ≤ (change N i p).1 := by
  have y := t.under
  have r := t.pos
  have b := t.good.len.trans (by rw [t.len] : width p + 2 = N + 2)
  have v : i+2 < s.length := by omega
  have v' : i+2 < p.1.length := by omega
  have d := deficit v v' e l h
  have j : 0 < first p.2 i := by
    by_contra! z
    have q := t.fields.2.2.2.1
    have g := formula t.good (i:=i) (by omega) (by rw [t.len];omega)
    rw [show first p.2 i=0 by omega,Digit.jump,Digit.parent_eq,show top p i=0 by omega,Digit.hzero,
      at_two (word t.good)] at g
    have f := a.min (by omega : 4 ≤ i+2) v;omega
  obtain ⟨u,z⟩ := a.real
  refine ⟨j,(t.fan j).coverY w y.le z ?_⟩
  by_cases k : 0 < top p i
  · have m : (lower p i).1 = p.1.take (i+2+1) := by rw [lower,if_pos k];rfl
    rw [m];exact lesser v (by rw [List.length_take];omega : i+2 < (p.1.take (i+2+1)).length)
      (by rw [List.take_take,min_eq_left (by omega)];exact e)
      (by rw [num_take _ (Nat.lt_succ_self _)];exact d)
  have no := (t.strip j (by omega)).no_gap
  have g : (lower p i).1 = p.1.take (i+2) ++ [num p.1 (i+2)-1] := by rw [lower,if_neg k];rfl
  have u : i+2 < (lower p i).1.length := by rw [g,List.length_append,List.length_take];simp;omega
  have t' : s.take (i+2) = (lower p i).1.take (i+2) := by
    rw [e,g,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self]
  have m : num (lower p i).1 (i+2) = num p.1 (i+2)-1 := by
    rw [g,num,List.getElem?_append_right (by rw [List.length_take];omega),List.length_take,
      min_eq_left v'.le,Nat.sub_self];rfl
  apply lesser v u t'
  apply (show num s (i+2) ≤ num (lower p i).1 (i+2) by omega).lt_of_ne
  intro f
  exact no (gap_transfer (by rw [take_digit v,take_digit u,t',f]) (a.gap _ (by omega) v))

end R5Series.Figure.All
