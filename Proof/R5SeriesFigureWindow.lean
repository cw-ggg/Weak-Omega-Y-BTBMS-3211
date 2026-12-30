import R5SeriesFigureDivide

/-! 在每一个停止区域中，两侧的公共前缀、首个失败位置和正父号单头都同步。 -/
set_option autoImplicit false
set_option maxHeartbeats 1030000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num)
open All (first erase Here State change Bare)
open R5PointAnchor (bare)
open Grid (dbl)
variable {p q t : Data} {K i j N r n : ℕ}

namespace Roof

theorem length (a : Roof K i r q) : q.1.length = i+2+1 := by rw [a.good.len,a.len]

theorem digits (a : Roof K i r q) : num q.1 (i+2) = num q.1 (r+2)+2 := by
  have l := a.wide
  rw [All.formula a.good (by omega : 2 ≤ i) (by rw [a.len];omega),a.public.1,
    Digit.jump,Digit.parent_eq,top_dbl a.mark,Digit.hzero]

theorem first_num (a : Roof K i r q) : 4 ≤ num q.1 (i+2) := by
  have b := a.wide
  exact (All.word a.good).min (by omega) (by rw [a.length];omega)

theorem base (a : Roof K i 0 q) : num q.1 (i+2) = 4 := by rw [a.digits,All.at_two (All.word a.good)]

theorem positive (a : Roof K i r q) (h : 0 < r) : 6 ≤ num q.1 (i+2) := by
  obtain ⟨_,b,v⟩ := a.public
  have g := b.resolve_left h.ne'
  rw [a.digits]
  have z := (All.word a.good).min (j:=r+2) (by omega) (by rw [a.length];omega);omega

theorem floor_digit (a : Roof K i r q) : num (erase q i).1 (i+2) = num q.1 (i+2)-1 := by
  have b : (q.1.take (i+2)).length = i+2 := by rw [List.length_take,a.length];omega
  rw [erase,num,List.getElem?_append_right b.le,b,Nat.sub_self];rfl

theorem flat_cut (a : Roof K i r q) : cut (Gate.flat i r q) i = cut q i := by
  rw [Gate.flat];split
  · have w := a.length
    apply Prod.ext
    · change (q.1.take (i+2) ++ [_]).take (i+2) = _
      rw [List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self];rfl
    apply All.cols_inj (p:=cut (erase q i) i) (q:=cut q i)
    rw [cols_cut,All.erase_cols,List.take_append_of_le_length,cols_cut,List.take_take,min_self]
    rw [List.length_take,show (cols q).length = i+1 from a.len];omega
  exact cut_cut _ le_rfl

end Roof

namespace Window

theorem ord (a : Window K i r p q) (e : EqualRank p.1 p.2) :
    (flat i r q).2 ≤ p.2 ∧ p.2 < q.2 :=
  ⟨(le a.roof.flat e).mp a.low,(lt e a.roof.good.rank).mp a.high⟩

theorem front (a : Window K i r p q) : p.1.take (i+2) = q.1.take (i+2) := by
  have t : (flat i r q).1.take (i+2) = q.1.take (i+2) := congrArg Prod.fst a.roof.flat_cut
  exact (All.take_le a.high.le _).antisymm (t.symm.trans_le (All.take_le a.low _))

theorem cut_eq (a : Window K i r p q) (e : EqualRank p.1 p.2) : cut p i = cut q i := by
  obtain ⟨l,h⟩ := a.ord e
  refine Prod.ext a.front ((All.cut_le h.le i).antisymm ?_)
  exact (congrArg Prod.snd a.roof.flat_cut.symm).trans_le (All.cut_le l i)

theorem prefix_good (a : Window K i r p q) (e : EqualRank p.1 p.2) : Good K (cut p i) := by
  rw [a.cut_eq e];exact a.roof.good.pre a.roof.wide

theorem deficit (a : Window K i r p q) : num p.1 (i+2) < num q.1 (i+2) := by
  refine All.deficit a.long (by rw [a.roof.length];omega) a.front a.high.le (fun d => ?_)
  rw [List.take_of_length_le a.roof.length.le] at d
  exact a.high.not_ge (d ▸ pre_le p.1 (i+2+1))

theorem zero (a : Window K i 0 p q) : num p.1 (i+2) < 4 := a.deficit.trans_eq a.roof.base

theorem positive (a : Window K i r p q) (h : 0 < r) :
    p.1.take (i+2+1) = (erase q i).1 ∧ 5 ≤ num p.1 (i+2) ∧ ¬ All.Gap p.1 (i+2) := by
  have l := a.low
  rw [flat,if_pos h] at l
  have z := a.roof.length
  have e : (erase q i).1.take (i+2) = p.1.take (i+2) := by
    rw [a.front,erase,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self]
  have b := a.roof.bare h
  have w := b.size
  have y := a.roof.positive h
  have v := a.deficit
  have t : num p.1 (i+2) = num q.1 (i+2)-1 := by
    have u := le_of_not_gt fun f => l.not_gt (All.lesser a.long (by omega) e.symm f)
    rw [a.roof.floor_digit] at u;omega
  have g : p.1.take (i+2+1) = (erase q i).1 := by rw [All.take_digit a.long,a.front,t];rfl
  exact ⟨g,by omega,fun d => b.no_gap (All.gap_transfer (by rw [g,List.take_of_length_le w.le]) d)⟩

theorem not_gap (a : Window K i r p q) : ¬ All.Gap p.1 (i+2) := by
  rcases Nat.eq_zero_or_pos r with rfl|h
  · have b := a.zero
    have t := a.roof.wide
    have d := a.front
    have e := (All.word a.roof.good).head
    have v (k : ℕ) (l : k < 5) : num p.1 k = num (R5PointWeak.A (K+4)) k := by
      rw [← Affine.num_take _ (by omega : k < i+2),d,Affine.num_take _ (by omega),
        ← Affine.num_take _ l,e]
    rintro ⟨k,l,g,f⟩
    rcases lt_trichotomy k 2 with u|rfl|u
    · have z := f _ u (by omega : 2 < i+2)
      rw [v 2 (by decide)] at z;change num p.1 (i+2) ≤ 2 at z
      rw [v k (by omega)] at g
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · change 1+2 ≤ _ at g;omega
      change K+4+2 ≤ _ at g;omega
    · rw [v 2 (by decide)] at g;change 2+2 ≤ _ at g;omega
    rcases (show 3 ≤ k from u).eq_or_lt with rfl|u
    · rw [v 3 (by decide)] at g;change K+6+2 ≤ _ at g;omega
    have x := (All.word a.roof.good).min u (by rw [a.roof.length];omega)
    rw [← Affine.num_take _ l,d,Affine.num_take _ l] at g;omega
  exact (a.positive h).2.2

end Window
end R5Series.Figure.Gate
