import R5SeriesFigureCycleRange

/-! 整个原窗口内的实际程序命中条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Cycle
open R5Translator (EqualRank)
open Fall (four whole marked Mark inject Read project)
variable {K k j r i n m : ℕ} {p q s t : Data}

def Tail (K : ℕ) (s t : Data) := t = crest s ∨ ∃ n m,
  stageY t.1 = n ∧ stageB t.2 = n ∧ countY t.1 = m ∧ countB t.2 = m ∧ (t = point s n m ∨
    Shape K true (restore false t) ∧ (restore false t).2 < (four (point s n m)).2 ∧
      t = whole (point s n m) (restore false t))

theorem shape_read (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (w : Read j p (pack j r p q) t) : Shape K true (body t) := by
  rw [w.body_eq,(unpack a g d.short.1 l).2.2.2.2.1];exact d

theorem point_window (b : Mark K j r p s) (n m : ℕ) : Window K j r (point s n m) p := by
  rcases ((initial b n).trans (lower b n m)).eq_or_lt with k|k
  · have e : Wave.Real K (point s n m) := .inr (point_short b n m).1
    rw [← e.eq b.limit.matched.1 k];exact b.occ.window b.roof b.pos
  exact (window b (floor b n m).matched.1.rank k ((higher b _ _).trans (inside b _).2).le).1

theorem lower_window (b : Mark K j r p s) (d : Short K q) (l : q.2 < (four (point s n m)).2)
    (e : EqualRank (whole (point s n m) q).1 (whole (point s n m) q).2) :
    Window K j r (whole (point s n m) q) p := by
  obtain ⟨_,a,c⟩ := bounds false b d.1 l
  exact (window b e (((initial b n).trans (lower b n m)).trans_lt a)
    ((c.trans (ceiling b n m)).trans (inside b _).2).le).1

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
    | @row _ i y s q f g d l n m =>
      have b := marked f g d.short l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (point_window b n m)
      have w := point_position b n m
      exact ⟨shape_read f g d l w.toRead,.inr ⟨_,_,w.left_stage,w.right_stage,w.left_count,w.right_count,
        .inl (by rw [w.pre])⟩⟩
    | @high _ i y s q f g d l v =>
      have b := marked f g d.short l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (crest_window b v)
      have w := crest_known b v
      exact ⟨shape_read f g d l w,.inl (congrArg crest w.pre.symm)⟩
    | @lower _ i y n m s q z f g d l v u =>
      have b := marked f g d.short l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (lower_window b v.short u e)
      have w := locate false b v.short.1 u
      refine ⟨shape_read f g d l w.toRead,.inr ⟨_,_,w.left_stage,w.right_stage,w.left_count,w.right_count,.inr ?_⟩⟩
      rw [w.pre,restore_project false b v.short.1 u];exact ⟨v,u,rfl⟩
  rintro ⟨d,f⟩
  obtain ⟨_,l,w⟩ := a.index e h
  refine ⟨K,?_⟩
  rcases f with c|⟨n,m,_,_,_,_,c|⟨v,k,c⟩⟩
  · have b := marked a.roof h d.short l
    have u := possible b (.inl e) (congrArg Prod.snd (c.trans (congrArg crest w)))
    rw [c,w];exact .high a.roof h d l u
  · rw [c,w];exact .row a.roof h d l n m
  have u : Shape K false (whole (point (slice t) n m) (restore false t)) := by
    rw [w] at k ⊢;exact .lower a.roof h d l v k
  rw [c];exact u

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
    | row f g d l n m => have z := (a.compare e (point_window (marked f g d.short l) n m)).2.2.1;omega
    | high f g d l v => have z := (a.compare e (crest_window (marked f g d.short l) v)).2.2.1;omega
    | lower f g d l v u => have z := (a.compare e (lower_window (marked f g d.short l) v.short u e)).2.2.1;omega
  rintro ⟨g,d⟩
  obtain ⟨_,h,u,_⟩ := g.read a.roof
  exact ⟨K,by rw [u];exact .power a.roof d h⟩

end R5Series.Figure.Gate.Cycle
