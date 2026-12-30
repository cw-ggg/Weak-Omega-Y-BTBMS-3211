import R5SeriesFigureWaveIndex

/-! 整个左闭右开的区间由相邻两次迭代之间的半开区间分割。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Wave
open Fall (Mark Read four)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r n m : ℕ} {p q s t : Data}

def Real (K : ℕ) (t : Data) := EqualRank t.1 t.2 ∨ Index K t

theorem Real.upper (a : Real K t) (g : Matched K s) (h : t.2 < s.2) : t.1 < s.1 := by
  rcases a with b|b
  · exact (lt b g.rank).mpr h
  exact (b.lt (.matched g)).mpr h

theorem Real.lower (a : Real K t) (g : Matched K s) (h : s.2 ≤ t.2) : s.1 ≤ t.1 := by
  apply le_of_not_gt;intro e
  rcases a with b|b
  · exact h.not_gt ((lt b g.rank).mp e)
  exact h.not_gt ((b.lt (.matched g)).mp e)

theorem Real.eq (a : Real K t) (g : Matched K s) (h : s.2 = t.2) : s = t := by
  refine Prod.ext ?_ h
  rcases a with b|b
  · exact (g.rank.identify b).mpr h
  exact ((Index.matched g).equal b).mpr h

theorem Real.known (b : Mark K j r p s) (a : Real K t) (l : s.2 ≤ t.2) (h : t.2 ≤ (peak s).2) :
    Read j p s t ∧ spanY t.1 = s.1.length ∧ spanB t.2 = width s := by
  rcases l.eq_or_lt with l|l
  · obtain rfl := a.eq b.limit.matched.1 l
    have w := b.occ.window b.roof b.pos
    have e := b.limit.matched.1.rank
    obtain ⟨x,y⟩ := b.occ.whole b.roof b.pos
    obtain ⟨i,k⟩ := w.indices e
    obtain ⟨u,v⟩ := w.head e b.pos
    refine ⟨⟨i,k,u,v,?_,rfl,by rw [b.roof.good.tier.1];exact ⟨w.tier,Zero.Window_tier w e⟩⟩,x,y⟩
    rw [slice,x,y,List.take_length];exact Prod.ext rfl (All.full _ le_rfl)
  rcases a with e|e
  · obtain ⟨_,_,x,y,_⟩ := sync b e l h
    exact ⟨read b e l h,x,y⟩
  obtain ⟨_,_,x,y,_⟩ := local_sync b e l h
  exact ⟨read_local b e l h,x,y⟩

theorem initial (b : Mark K j r p s) (n : ℕ) : s.2 ≤ (row s n).2 := by
  have l : (row s 0).2 ≤ (row s n).2 := (order b).monotone (Nat.zero_le n)
  rw [row_zero] at l;exact l

theorem ceiling (b : Mark K j r p s) (n : ℕ) : (four (row s n)).2 < (peak s).2 := by
  rw [← row_succ];exact under b _

theorem cap (b : Mark K j r p s) (n : ℕ) : (four (row s n)).2 < (Ord.V (K+1) 2).val.val :=
  (ceiling b n).trans (short b).2

structure Position (j n : ℕ) (p s t : Data) : Prop extends Read j p s t where
  left_count : countY t.1 = n
  right_count : countB t.2 = n
  first_len : spanY t.1 = s.1.length
  second_len : spanB t.2 = width s
  first_pre : t.1.take (row s n).1.length = (row s n).1
  second_pre : (cols t).take (width (row s n)) = cols (row s n)

theorem position (b : Mark K j r p s) (a : Real K t) (l : (row s n).2 ≤ t.2)
    (h : t.2 < (four (row s n)).2) : Position j n p s t := by
  obtain ⟨d,g,k⟩ := a.known b ((initial b n).trans l) (h.trans (ceiling b n)).le
  obtain ⟨v,w⟩ := (floor b n).matched
  obtain ⟨i,o,x,y⟩ := count_eq g k l h (a.lower v l) (a.upper w h)
  exact ⟨d,i,o,g,k,by rw [row_len];exact x,by rw [row_width];exact y⟩

theorem row_position (b : Mark K j r p s) (n : ℕ) : Position j n p s (row s n) :=
  position b (.inr (row_short b n).1) le_rfl (by rw [← row_succ];exact step b n)

theorem split (b : Mark K j r p s) (a : Real K t) (l : s.2 ≤ t.2) (h : t.2 < (peak s).2) :
    ∃! n, (row s n).2 ≤ t.2 ∧ t.2 < (four (row s n)).2 := by
  have ex : ∃ n, t.2 < (four (row s n)).2 := by
    obtain ⟨z,e⟩ : ∃ z : R5WReselectReview.Cut, t.2 = z.val.val := by
      rcases a with ⟨_,_,_,m,_⟩|⟨_,_,rfl,_⟩
      · exact ⟨_,m.symm⟩
      exact ⟨_,rfl⟩
    obtain ⟨n,v⟩ := cofinal b e h
    exact ⟨n+1,by rw [← row_succ];exact v.trans_lt (step b _)⟩
  have u := Nat.find_spec ex
  have v : (row s (Nat.find ex)).2 ≤ t.2 := by
    cases e : Nat.find ex with
    | zero => rw [row_zero];exact l
    | succ n =>
      have o := Nat.find_min ex (show n < Nat.find ex by omega)
      rw [row_succ];exact le_of_not_gt o
  refine ⟨_,⟨v,u⟩,?_⟩
  rintro m ⟨c,d⟩
  exact (position b a c d).left_count.symm.trans (position b a v u).left_count

end R5Series.Figure.Gate.Wave
