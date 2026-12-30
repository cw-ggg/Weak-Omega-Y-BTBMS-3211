import R5SeriesFigureArchRead

/-! 非增指标路径及相邻幂式准确表示闭区间内的全部主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open R5Series.Figure.Gate.Zero (Clean)
open Fall (whole raise)

def Image (K : ℕ) (δ : Bool) (j r : ℕ) (p q t : Data) := t = peak (pack j r p q) ∨
  ∃ ls z n, Seat K j r p q ls z ∧ (t = row z n ∨
    ∃ c, Short K c ∧ c.2 < (four (row z n)).2 ∧ t = project δ (row z n) c)

theorem whole_iff (u : Roof K j r p) (g : 0 < r) (m0 : Short K q) (l : q.2 < p.2)
    (e : EqualRank t.1 t.2) (h : (pack j r p q).2 ≤ t.2) (k : t.2 ≤ (peak (pack j r p q)).2) :
    Image K false j r p q t ↔ R5Global.Atom t.1 := by
  have m := marked u g m0 l
  constructor
  · rintro (rfl|⟨_,_,n,v,rfl|⟨_,b0,c0,rfl⟩⟩)
    · exact Zero.matched_atom (high m (possible m (.inl e) rfl)).matched
    · exact Zero.matched_atom (v.floor n).matched.1
    exact (Fall.point (v.floor n) (v.cap_four n) b0.1 c0).2.1
  intro a0
  have o : Real K t := .inl e
  rcases k.eq_or_lt with d0|d0
  · exact .inl (o.eq (high m (possible m o d0)).matched d0.symm).symm
  obtain ⟨⟨ls,z,n⟩,⟨v,f,b0⟩,_⟩ := unique u g m0 l o h d0
  refine .inr ⟨ls,z,n,v,?_⟩
  rcases f.eq_or_lt with y|y
  · exact .inl (o.eq (v.floor n).matched.1 y).symm
  obtain ⟨c,i0,j0,rfl⟩ := (Fall.whole_iff (v.floor n) (v.cap_four n) y b0 e).mpr a0
  exact .inr ⟨_,⟨i0,j0.trans (v.cap_four n)⟩,j0,rfl⟩
theorem raised_iff (u : Roof K j r p) (g : 0 < r) (m0 : Short K q) (l : q.2 < p.2)
    (e : Index K t) (h : (pack j r p q).2 ≤ t.2) (k : t.2 ≤ (peak (pack j r p q)).2) :
    Image K true j r p q t ↔ Clean t.1 := by
  have m := marked u g m0 l
  constructor
  · rintro (rfl|⟨_,_,n,v,rfl|⟨_,b0,c0,rfl⟩⟩)
    · exact Zero.fixed_clean ((high m (possible m (.inr e) rfl)).short m) (high m (possible m (.inr e) rfl)).matched
    · exact Zero.fixed_clean (v.short n) (v.floor n).matched.1
    exact Fall.raise_clean (v.floor n) (v.cap_four n) b0.1 c0
  intro a0
  have o : Real K t := .inr e
  rcases k.eq_or_lt with d0|d0
  · exact .inl (o.eq (high m (possible m o d0)).matched d0.symm).symm
  obtain ⟨⟨ls,z,n⟩,⟨v,f,b0⟩,_⟩ := unique u g m0 l o h d0
  refine .inr ⟨ls,z,n,v,?_⟩
  rcases f.eq_or_lt with y|y
  · exact .inl (o.eq (v.floor n).matched.1 y).symm
  obtain ⟨c,i0,j0,rfl⟩ := (Fall.raised_iff (v.floor n) (v.cap_four n) y b0 e).mpr a0
  exact .inr ⟨_,⟨i0,j0.trans (v.cap_four n)⟩,j0,rfl⟩
end R5Series.Figure.Gate.Arch
