import R5SeriesFigurePlus

/-! 双向平移保持活动峰及其降板上的全部内部引用。 -/
set_option autoImplicit false
namespace R5Series.Figure.Affine
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table

private theorem correspond_of_eq {A B : Table} {d e x a z b : ℕ} {h g : Addr}
    (c : Cross A d e) (v : Maps d e A B A.n) (p : A.Peak x h a) (l : d ≤ a)
    (q : B.Peak z g b) (X : mv d e x = z) (H : h.map (mv d e) = g) (L : mv d e a = b) :
    Maps d e p.down q.down p.down.n := by
  subst z g b
  rw [p.down_n]
  exact Maps.correspond c v p l q

theorem align {A B : Table} {d e x a : ℕ} {h : Addr}
    (c : Cross A d e) (u : Cross B e d) (w : A.n+e = B.n+d) (y : A.n = x+1)
    (v : Maps d e A B A.n) (t : Maps e d B A B.n) (p : A.Peak x h a) (l : d ≤ a) :
    ∃ q : B.Peak (mv d e x) (h.map (mv d e)) (mv d e a),
      Maps d e p.down q.down p.down.n ∧ Maps e d q.down p.down q.down.n := by
  have dx := l.trans p.left.le
  have last : B.n = mv d e x + 1 := by unfold mv; split <;> omega
  have image := v l p.bound p.bit
  rcases split_last B (mv d e x) with blank | ⟨g,b,q⟩
  · exact (blank image).elim
  have eb := u.active q (mv_ge l) image
  have pre := t eb (by omega : mv d e x < B.n) q.bit
  rw [mv_cancel dx] at pre
  have high := p.high pre
  have addr : h.map (mv d e) = g := by
    refine le_antisymm (q.high image).1 (le_of_not_gt fun lt => high.1.not_gt ?_)
    exact (back_addr c l p.bit).symm.trans_lt ((mv_lt u (mv_ge l) image eb q.bit).mpr lt)
  subst g
  have col : mv d e a = b := by
    have back := high.2 (back_addr c l p.bit)
    refine le_antisymm ((q.high image).2 rfl) (le_of_not_gt fun lt => back.not_gt ?_)
    exact (mv_cancel (e:=e) l).symm.trans_lt ((mv_inc (e:=d) (mv_ge l)).mpr lt)
  subst b
  exact ⟨q,correspond_of_eq c v p l q rfl rfl rfl,
    correspond_of_eq u t q eb p (mv_cancel dx) (back_addr c l p.bit) (mv_cancel l)⟩

end R5Series.Figure.Affine
