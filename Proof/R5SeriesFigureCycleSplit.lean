import R5SeriesFigureCycleCount

/-! 上确界生成性与二重分段的唯一性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Cycle
open R5Translator (EqualRank)
open Fall (Mark Read four)
open Wave (Real peak row)
variable {K j r n m i : ℕ} {p q s t : Data}

theorem split (b : Mark K j r p s) (a : Real K t) (l : s.2 ≤ t.2) (h : t.2 < (crest s).2) :
    ∃! k : ℕ × ℕ, (point s k.1 k.2).2 ≤ t.2 ∧ t.2 < (four (point s k.1 k.2)).2 := by
  obtain ⟨n,m,q,e⟩ := cut_into b a l h
  have w := position b a q e
  refine ⟨(n,m),⟨q,e⟩,?_⟩
  rintro ⟨i,j⟩ ⟨u,v⟩
  have z := position b a u v
  exact Prod.ext (z.left_stage.symm.trans w.left_stage) (z.left_count.symm.trans w.left_count)

theorem point_position (b : Mark K j r p s) (n m : ℕ) : Position j n m p s (point s n m) :=
  position b (.inr (point_short b n m).1) le_rfl (by rw [← succ];exact order_in b _ (Nat.lt_succ_self _))

theorem possible (b : Mark K j r p s) (a : Real K t) (e : t.2 = (crest s).2) : ¬ Tight j r s := by
  intro h
  obtain ⟨_,v⟩ := ordinary a
  obtain ⟨n,u⟩ := cofinal b v (e.trans_lt (early b h).2)
  exact (u.trans (inside b n).2).ne e

theorem crest_iff (b : Mark K j r p s) : (∃ t, Real K t ∧ t.2 = (crest s).2) ↔ ¬ Tight j r s :=
  ⟨fun ⟨_,a,e⟩ => possible b a e, fun h => ⟨crest s,.inl (delayed b h).upper.rank,rfl⟩⟩

theorem crest_known (b : Mark K j r p s) (h : ¬ Tight j r s) : Read j p s (crest s) :=
  (known b (.inl (delayed b h).upper.rank) (inside b 0).2.le le_rfl).1

theorem crest_short (b : Mark K j r p s) (h : ¬ Tight j r s) : Short K (crest s) := by
  have a := short b;rw [limit,if_neg h] at a;exact a

theorem crest_window (b : Mark K j r p s) (h : ¬ Tight j r s) : Window K j r (crest s) p :=
  (window b (delayed b h).upper.rank (inside b 0).2 le_rfl).1

end R5Series.Figure.Gate.Cycle
