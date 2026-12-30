import R5SeriesFigureCycleNew

/-! 以统一字面界切分真实点。两种模式下的全部主项均能由端点和从本侧恢复的指数表示。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle
open Fall (four whole raise project Mark)
open R5Translator (EqualRank)
open Wave (Real)
open R5Series.Figure.Gate.Zero (Clean)
variable {K j r n m : ℕ} {p q s t : Data} {δ : Bool}

def Image (K : ℕ) (δ : Bool) (s t : Data) := t = crest s ∨ ∃ n m,
  stageY t.1 = n ∧ stageB t.2 = n ∧
  countY t.1 = m ∧ countB t.2 = m ∧ (t = point s n m ∨
    Short K (restore δ t) ∧ (restore δ t).2 < (four (point s n m)).2 ∧
      t = project δ (point s n m) (restore δ t))

theorem whole_iff (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 ≤ t.2) (u : t.2 ≤ (crest s).2) :
    Image K false s t ↔ R5Global.Atom t.1 := by
  constructor
  · rintro (rfl|⟨n,m,_,_,_,_,rfl|⟨z,k,h⟩⟩)
    · exact Zero.matched_atom (delayed b (possible b (.inl e) rfl)).upper
    · exact Zero.matched_atom (floor b n m).matched.1
    rw [h];exact (Fall.point (floor b n m) (cap b n m) z.1 k).2.1
  intro a
  have o : Real K t := .inl e
  rcases u.eq_or_lt with d|d
  · exact .inl (o.eq (delayed b (possible b o d)).upper d.symm).symm
  obtain ⟨n,m,f,g⟩ := cut_into b o l d
  have k := position b o f g
  refine .inr ⟨n,m,k.left_stage,k.right_stage,k.left_count,k.right_count,?_⟩
  rcases f.eq_or_lt with y|y
  · exact .inl (o.eq (floor b n m).matched.1 y).symm
  obtain ⟨q,v,w,rfl⟩ := (Fall.whole_iff (floor b n m) (cap b n m) y g e).mpr a
  right
  have c : restore false (whole (point s n m) q) = q := restore_project false b v w
  rw [c];exact ⟨⟨v,w.trans (cap b n m)⟩,w,rfl⟩

theorem raised_iff (b : Mark K j r p s) (e : Index K t) (l : s.2 ≤ t.2) (u : t.2 ≤ (crest s).2) :
    Image K true s t ↔ Clean t.1 := by
  constructor
  · rintro (rfl|⟨n,m,_,_,_,_,rfl|⟨z,k,h⟩⟩)
    · exact Zero.fixed_clean (crest_short b (possible b (.inr e) rfl)) (delayed b (possible b (.inr e) rfl)).upper
    · exact Zero.fixed_clean (point_short b n m) (floor b n m).matched.1
    rw [h];exact Fall.raise_clean (floor b n m) (cap b n m) z.1 k
  intro a
  have o : Real K t := .inr e
  rcases u.eq_or_lt with d|d
  · exact .inl (o.eq (delayed b (possible b o d)).upper d.symm).symm
  obtain ⟨n,m,f,g⟩ := cut_into b o l d
  have k := position b o f g
  refine .inr ⟨n,m,k.left_stage,k.right_stage,k.left_count,k.right_count,?_⟩
  rcases f.eq_or_lt with y|y
  · exact .inl (o.eq (floor b n m).matched.1 y).symm
  obtain ⟨q,v,w,rfl⟩ := (Fall.raised_iff (floor b n m) (cap b n m) y g e).mpr a
  right
  have c : restore true (raise (point s n m) q) = q := restore_project true b v w
  rw [c];exact ⟨⟨v,w.trans (cap b n m)⟩,w,rfl⟩

theorem index_sizes (b : Mark K j r p s) (d : Short K (restore true t))
    (u : (restore true t).2 < (four (point s n m)).2) (e : t = project true (point s n m) (restore true t)) :
    (restore true t).1.length < t.1.length ∧ width (restore true t) < width t := by
  obtain ⟨_,_,i,k⟩ := sizes true b d.1 u
  rw [← e] at i k;exact ⟨i rfl,k⟩

end R5Series.Figure.Gate.Cycle
