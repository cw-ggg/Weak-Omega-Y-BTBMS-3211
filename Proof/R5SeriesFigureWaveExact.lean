import R5SeriesFigureWaveRun

/-! 整个原失配窗口中的精确成功域。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Wave
open R5Translator (EqualRank)
open Fall (four whole marked Mark inject Read project)
variable {K k j r i n : ℕ} {p q s t : Data}

def Tail (K : ℕ) (s t : Data) := t = peak s ∨ ∃ n,
  countY t.1 = n ∧ countB t.2 = n ∧ (t = row s n ∨
    Shape K true (restore false t) ∧ (restore false t).2 < (four (row s n)).2 ∧
      t = whole (row s n) (restore false t))

theorem shape_read (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (w : Read j p (pack j r p q) t) : Shape K true (body t) := by
  rw [w.body_eq,(unpack a g d.short.1 l).2.2.2.2.1];exact d

theorem row_window (a : Mark K j r p s) (n : ℕ) : Window K j r (row s n) p := by
  cases n with
  | zero => rw [row_zero];exact a.occ.window a.roof a.pos
  | succ n => exact (window a (floor a _).matched.1.rank ((initial a n).trans_lt (step a _)) (under a _).le).1

theorem positive_exact (a : Window K j r t p) (e : EqualRank t.1 t.2) (h : 0 < r) :
    Success t ↔ Shape K true (body t) ∧ Tail K (slice t) t := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a.no_good e g).elim
    | @power _ i s q f d l =>
      have u := Zero.Image.window f ⟨_,d.short.1,l,rfl⟩
      have z := (a.compare e u).2.2.1;omega
    | @row _ i m s q f g d l n =>
      have b := marked f g d.short l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (row_window b n)
      have w := row_position b n
      exact ⟨shape_read f g d l w.toRead,.inr ⟨_,w.left_count,w.right_count,.inl (by rw [w.pre])⟩⟩
    | @peak _ i m s q f g d l =>
      have b := marked f g d.short l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (window b e (bottom_peak b) le_rfl).1
      have w := read_peak b
      exact ⟨shape_read f g d l w,.inl (congrArg peak w.pre.symm)⟩
    | @lower _ i m n s q z f g d l v u =>
      have b := marked f g d.short l
      obtain ⟨_,l0,u0⟩ := bounds false b v.short.1 u
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (window b e ((initial b _).trans_lt l0) (u0.trans (ceiling b _)).le).1
      have w := locate false b v.short.1 u
      refine ⟨shape_read f g d l w.toRead,.inr ⟨_,w.left_count,w.right_count,.inr ?_⟩⟩
      rw [w.pre,restore_project false b v.short.1 u];exact ⟨v,u,rfl⟩
  rintro ⟨d,f⟩
  obtain ⟨_,l,w⟩ := a.index e h
  refine ⟨K,?_⟩
  rcases f with m|⟨n,_,_,m|⟨v,k,m⟩⟩
  · rw [m,w];exact .peak a.roof h d l
  · rw [m,w];exact .row a.roof h d l n
  have u : Shape K false (whole (row (slice t) n) (restore false t)) := by
    rw [w] at k ⊢;exact .lower a.roof h d l v k
  rw [m];exact u

theorem zero_exact (a : Window K j 0 t p) (e : EqualRank t.1 t.2) :
    Success t ↔ Zero.Image K j p t ∧ Shape K true (Zero.un j t) := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a.no_good e g).elim
    | @power _ i s q f d l =>
      have w : Zero.Image k i s (inject false i s q) := ⟨_,d.short.1,l,rfl⟩
      obtain ⟨rfl,rfl,_,rfl⟩ := a.compare e (w.window f)
      exact ⟨w,by rw [inject,if_neg (by decide),Zero.unpack f d.short.1 l];exact d⟩
    | row f g d l n => have z := (a.compare e (row_window (marked f g d.short l) n)).2.2.1;omega
    | peak f g d l =>
      have b := marked f g d.short l
      have z := (a.compare e (window b e (bottom_peak b) le_rfl).1).2.2.1;omega
    | lower f g d l v u =>
      have b := marked f g d.short l
      obtain ⟨_,l0,u0⟩ := bounds false b v.short.1 u
      have z := (a.compare e (window b e ((initial b _).trans_lt l0) (u0.trans (ceiling b _)).le).1).2.2.1;omega
  rintro ⟨g,d⟩
  obtain ⟨_,h,u,_⟩ := g.read a.roof
  exact ⟨K,by rw [u];exact .power a.roof d h⟩

end R5Series.Figure.Gate.Wave
