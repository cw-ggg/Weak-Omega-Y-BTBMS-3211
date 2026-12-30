import R5SeriesFigureGate

/-! 半开区间中的每一个等秩对要么是完整双头点，要么位于两个相邻双头前缀限定的区域。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num)
open All (first erase Here State change lower cost Bare)
open Grid (dbl)
variable {p q t : Data} {K i j N r n : ℕ}

theorem pre_le (s : List ℕ) (i : ℕ) : s.take i ≤ s := by
  rcases le_or_gt s.length i with h|h
  · rw [List.take_of_length_le h]
  have v := List.take_append_drop i s
  rw [List.drop_eq_getElem_cons h] at v
  apply le_of_lt
  apply (List.lt_iff_lex_lt _ _).mpr
  have b := List.Lex.append_left (· < ·) (List.Lex.nil (a:=s[i]) (l:=s.drop (i+1))) (s.take i)
  rw [v,List.append_nil] at b;exact b

theorem roof (a : Here K N i q) (z : top q i = 0) : Roof K i (first q.2 i) (cut q (i+1)) := by
  have w := a.pos
  have l := a.under
  have t := a.fields.2.2.2.2
  rw [z] at t
  exact ⟨a.good.pre (by omega),w,by rw [width_cut,a.len];omega,
    by rw [cols_cut,List.getElem?_take_of_lt (Nat.lt_succ_self i),t]⟩

theorem trim (_a : Here K N i q) (z : top q i = 0) (h : 0 < first q.2 i) :
    (flat i (first q.2 i) (cut q (i+1))).1 = (All.lower q i).1 := by
  rw [flat,if_pos h,All.lower,if_neg (by omega)]
  change (q.1.take (i+1+2)).take (i+2) ++ [num (q.1.take (i+1+2)) (i+2)-1] = _
  rw [List.take_take,min_eq_left (by omega),Affine.num_take _ (by omega)];rfl

theorem mismatch (a : Band K p) (v : p.1.length = N+2) (b : Here K N i q)
    (e : p.1.take (i+2) = q.1.take (i+2)) (d : p.1 < (cut q (i+1)).1) :
    Divide K p ∨ 0 < first q.2 i ∧ p.1 ≤ (change N i q).1 := by
  have w := b.under
  by_cases t : 0 < first q.2 i
  · rcases lt_or_ge p.1 (All.lower q i).1 with l|l
    · obtain ⟨y,u⟩ := a.real
      exact .inr ⟨t,(b.fan t).coverY v w.le u l⟩
    have z : top q i = 0 := by
      by_contra! r
      rw [All.lower,if_pos (Nat.pos_of_ne_zero r)] at l
      exact d.not_ge l
    exact .inl (.inr ⟨_,_,_,roof b z,by rw [trim b z t];exact l,d,by omega⟩)
  have z := b.fields.2.2.2.1
  refine .inl (.inr ⟨_,_,_,roof b (by omega),?_,d,by omega⟩)
  rw [flat,if_neg t,cut_cut _ (Nat.le_succ _)]
  change q.1.take (i+2) ≤ p.1
  rw [← e];exact pre_le _ _

theorem advance (a : Band K p) (v : p.1.length = N+2) (b : State K N i q)
    (e : p.1.take (i+2) = q.1.take (i+2)) (l : p.1 ≤ q.1) (d : All.cost N i q ≤ n) : Divide K p := by
  induction n using Nat.strong_induction_on generalizing q i with
  | h n ih =>
    have u := b.bound
    have z : q.1.length = N+2 := b.good.len.trans (congrArg (·+2) b.len)
    rcases u.eq_or_lt with rfl|u
    · rw [List.take_of_length_le v.le,List.take_of_length_le z.le] at e
      have f := Prod.ext e ((a.rank.identify b.good.rank).mp e)
      exact .inl (f.symm ▸ b.good)
    by_cases g : p.1.take (i+1+2) = q.1.take (i+1+2)
    · exact ih _ ((b.forward u).trans_le d) (b.advance u) g l le_rfl
    have t := All.deficit (by omega : i+2 < p.1.length) (by omega : i+2 < q.1.length) e l g
    have h : p.1 < (cut q (i+1)).1 := by
      change p.1 < q.1.take (i+1+2)
      apply All.lesser (by omega : i+2 < p.1.length) (by rw [List.length_take];omega)
      · rw [List.take_take,min_eq_left (by omega),e]
      rw [Affine.num_take _ (by omega)];exact t
    rcases mismatch a v (b.here u) e h with r|⟨m,c⟩
    · exact r
    obtain ⟨j,k,_⟩ := (b.here u).next m
    have y := (j.good.pre b.pos).of_cols (b.good.pre b.pos) (by rw [cols_cut,cols_cut,k])
    exact ih _ ((b.down u m).trans_le d) (b.back u m) (e.trans (congrArg Prod.fst y).symm) c le_rfl

theorem divide (a : Band K p) : Divide K p := by
  have w := a.wide
  have e : p.1.length = p.1.length-2+2 := by omega
  have t := State.start K (show 3 ≤ p.1.length-2 by omega)
  exact advance a e t (a.base.trans (All.word t.good).head.symm) (a.bound e) t.start_cost

end R5Series.Figure.Gate
