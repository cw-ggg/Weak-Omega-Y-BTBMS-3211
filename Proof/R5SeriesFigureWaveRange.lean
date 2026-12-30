import R5SeriesFigureWaveExact

/-! 相邻各段拼成一个完整半闭区间。两种模式下的全部主项均能由端点和从本侧恢复的指数表示。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Wave
open Fall (four whole raise project Mark)
open R5Translator (EqualRank)
open R5Series.Figure.Gate.Zero (Clean)
variable {K j r n : ℕ} {p q s t : Data} {δ : Bool}

def Image (K : ℕ) (δ : Bool) (s t : Data) := t = peak s ∨ ∃ n,
  countY t.1 = n ∧ countB t.2 = n ∧ (t = row s n ∨
    Short K (restore δ t) ∧ (restore δ t).2 < (four (row s n)).2 ∧
      t = project δ (row s n) (restore δ t))

theorem whole_iff (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 ≤ t.2) (u : t.2 ≤ (peak s).2) :
    Image K false s t ↔ R5Global.Atom t.1 := by
  constructor
  · rintro (rfl|⟨n,_,_,rfl|⟨z,k,h⟩⟩)
    · exact Zero.matched_atom (matched b)
    · exact Zero.matched_atom (floor b n).matched.1
    rw [h];exact (Fall.point (floor b n) (cap b n) z.1 k).2.1
  intro a
  have o : Real K t := .inl e
  rcases u.eq_or_lt with d|d
  · exact .inl (o.eq (matched b) d.symm).symm
  obtain ⟨n,⟨f,g⟩,_⟩ := split b o l d
  have k := position b o f g
  refine .inr ⟨n,k.left_count,k.right_count,?_⟩
  rcases f.eq_or_lt with y|y
  · exact .inl (o.eq (floor b _).matched.1 y).symm
  obtain ⟨q,v,w,rfl⟩ := (Fall.whole_iff (floor b n) (cap b n) y g e).mpr a
  right
  have c : restore false (whole (row s n) q) = q := restore_project false b v w
  rw [c];exact ⟨⟨v,w.trans (cap b n)⟩,w,rfl⟩

theorem raised_iff (b : Mark K j r p s) (e : Index K t) (l : s.2 ≤ t.2) (u : t.2 ≤ (peak s).2) :
    Image K true s t ↔ Clean t.1 := by
  constructor
  · rintro (rfl|⟨n,_,_,rfl|⟨z,k,h⟩⟩)
    · exact Zero.fixed_clean (short b) (matched b)
    · exact Zero.fixed_clean (row_short b n) (floor b n).matched.1
    rw [h];exact Fall.raise_clean (floor b n) (cap b n) z.1 k
  intro a
  have o : Real K t := .inr e
  rcases u.eq_or_lt with d|d
  · exact .inl (o.eq (matched b) d.symm).symm
  obtain ⟨n,⟨f,g⟩,_⟩ := split b o l d
  have k := position b o f g
  refine .inr ⟨n,k.left_count,k.right_count,?_⟩
  rcases f.eq_or_lt with y|y
  · exact .inl (o.eq (floor b _).matched.1 y).symm
  obtain ⟨q,v,w,rfl⟩ := (Fall.raised_iff (floor b n) (cap b n) y g e).mpr a
  right
  have c : restore true (raise (row s n) q) = q := restore_project true b v w
  rw [c];exact ⟨⟨v,w.trans (cap b n)⟩,w,rfl⟩

theorem index_sizes (b : Mark K j r p s) (d : Short K (restore true t))
    (u : (restore true t).2 < (four (row s n)).2) (e : t = project true (row s n) (restore true t)) :
    (restore true t).1.length < t.1.length ∧ width (restore true t) < width t := by
  obtain ⟨_,_,i,k⟩ := sizes true b d.1 u
  rw [← e] at i k;exact ⟨i rfl,k⟩

end R5Series.Figure.Gate.Wave
