import R5SeriesFigureSharp

/-! 每条公开路径均能把下一个双头降到第二父号为零。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Series.Figure.Nest.Floor
open Affine (num)
variable {K j i m n : ℕ} {p q : Data}

private theorem descend (s : Script K (j+1) j p) :
    ∃ q, Last j q ∧ Reach K q ∧ cut q j = cut p j := by
  generalize h : top p j = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have t := s.valid
    have v : j < j+1 := Nat.lt_succ_self _
    have w := t.2.2.1
    rcases (Nat.zero_le n).eq_or_lt with z|u
    · exact ⟨p,⟨w,t.2.1,by rw [t.1.adjacent w (by rw [t.2.1];omega),h,← z],_,t.1⟩,t.1,rfl⟩
    have h' : 0 < top p j := u.trans_eq h.symm
    obtain ⟨e,a⟩ := s.project v h'
    obtain ⟨q,b,r,d⟩ := ih _ (a.trans_eq h) (s.change v h') rfl
    exact ⟨q,b,r,d.trans e⟩

theorem extend (s : Reach K p) : ∃ q, Last (width p) q ∧ Reach K q ∧ cut q (width p) = p := by
  obtain ⟨q,t,v⟩ := s.normal (width p+1) (Nat.le_succ _)
  obtain ⟨u,a,w,d⟩ := descend t
  exact ⟨u,a,w,d.trans v⟩

theorem previous (b : Last j p) : num p.1 (j+2) = num p.1 (j+1) + 2 := by
  obtain ⟨K,s⟩ := b.path
  have w := b.wide
  have h := Digit.formula s w (by rw [b.len];omega)
  have y := (LastSize b).1
  rw [List.getElem?_eq_getElem (by omega : j+1 < p.1.length),Option.map_some] at h
  rw [num,num,h,List.getElem?_eq_getElem (by omega),Option.getD_some,Option.getD_some]
  have f : Digit.parent p.2 j = 0 := top_dbl b.mark
  rw [Digit.jump,f,Digit.hzero]

def single (p : Data) : Data :=
  (p.1 ++ [p.1.getLast?.getD 0 + 1],.node (p.2.cols ++ [[(p.2.cols.length-1,.empty)]]))

theorem single_stop (b : Last j p) : single (cut p j) = stop j p := by
  have w := b.wide
  have s := (LastSize b).1
  have c := (LastSize b).2
  have v : (p.1.take (j+2)).getLast?.getD 0 = num p.1 (j+1) := by
    rw [List.getLast?_eq_getElem?,prefix_len b,show j+2-1=j+1 by omega,
      List.getElem?_take_of_lt (by omega)];rfl
  apply Prod.ext
  · change p.1.take (j+2) ++ [(p.1.take (j+2)).getLast?.getD 0 + 1] = _
    rw [v,stop,cut,edge,plug,mountY,Affine.step,List.take_append,
      List.take_of_length_le (by rw [prefix_len b];omega : (p.1.take (j+2)).length ≤ j+1+2),prefix_len b,
      show j+1+2-(j+2)=1 by omega,Power.root,Program.v]
    simp only [List.drop_succ_cons,List.drop_zero,List.map_cons,List.map_nil,
      List.take_succ_cons,List.take_zero]
    rw [previous b,show 2+(num p.1 (j+1)+2)-3=num p.1 (j+1)+1 by omega]
  rw [ordinary b,single,cut,BTBMS.Tree.cols,List.length_take,c,min_eq_left (by omega)]

theorem single_matched (a : Reach K p) : Matched K (single p) := by
  obtain ⟨q,b,g,e⟩ := extend a
  have z := strict b
  rw [g.good.tier.1,← single_stop b,e] at z;exact z.1

theorem correct (b : Last j p) : (single (cut p j)).1 = (next (edge j p) 0).1 ∧
    (single (cut p j)).2 < (next (edge j p) 0).2 := by
  rw [single_stop b]
  exact ⟨first b,(strict b).2⟩

end R5Series.Figure.Nest.Floor
