import R5SeriesFigureFallTotal

/-! 每个原始分歧窗口中程序成功的充要条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank)
variable {K k j r i n : ℕ} {p q s t : Data}

def Tail (K : ℕ) (s t : Data) := t = s ∨ t = four s ∨
  Shape K true (un t) ∧ (un t).2 < (four s).2 ∧ t = whole s (un t)

theorem port (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    Shape K true (body (pack j r p q)) ∧ Tail K (slice (pack j r p q)) (pack j r p q) := by
  rw [(unpack a g d.short.1 l).2.2.2.2.1]
  obtain ⟨x,y⟩ := (marked a g d.short l).occ.whole a g
  refine ⟨d,.inl ?_⟩
  rw [slice,x,y,List.take_length];exact Prod.ext rfl (All.full _ le_rfl).symm

theorem body_shape (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (w : Read j p (pack j r p q) t) : Shape K true (body t) := by
  rw [w.body_eq,(unpack a g d.short.1 l).2.2.2.2.1];exact d

theorem positive_exact (a : Window K j r t p) (e : EqualRank t.1 t.2) (h : 0 < r) :
    Success t ↔ Shape K true (body t) ∧ Tail K (slice t) t := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a.no_good e g).elim
    | @port _ i m s q f g d l =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e ((marked f g d.short l).occ.window f g)
      exact port f g d l
    | @power _ i s q f d l =>
      have u := Zero.Image.window f ⟨_,d.short.1,l,rfl⟩
      have z := (a.compare e u).2.2.1;omega
    | @four _ i m s q f g d l =>
      have b := marked f g d.short l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (b.window e (four_lt b) le_rfl).1
      have w := read_four b
      exact ⟨body_shape f g d l w,.inr (.inl (congrArg four w.pre.symm))⟩
    | @lower _ i m s q z f g d l v u =>
      have b := marked f g d.short l
      obtain ⟨_,_,l0,u0⟩ := point b.limit b.short.2.2 v.short.1 u
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (b.window e l0 u0.le).1
      have w := read_project false b v.short.1 u
      refine ⟨body_shape f g d l w,.inr (.inr ?_)⟩
      rw [w.pre,show project false (pack i m s q) z = whole (pack i m s q) z from rfl,un_whole b v.short.1 u]
      exact ⟨v,u,rfl⟩
  rintro ⟨d,f⟩
  obtain ⟨_,l,w⟩ := a.index e h
  refine ⟨K,?_⟩
  rcases f with m|m|⟨v,k,m⟩
  · rw [m,w];exact .port a.roof h d l
  · rw [m,w];exact .four a.roof h d l
  have u : Shape K false (whole (slice t) (un t)) := by
    rw [w] at k ⊢;exact .lower a.roof h d l v k
  rw [m];exact u

theorem zero_exact (a : Window K j 0 t p) (e : EqualRank t.1 t.2) :
    Success t ↔ Zero.Image K j p t ∧ Shape K true (Zero.un j t) := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a.no_good e g).elim
    | port f g d l => have z := (a.compare e ((marked f g d.short l).occ.window f g)).2.2.1;omega
    | @power _ i s q f d l =>
      have w : Zero.Image k i s (inject false i s q) := ⟨_,d.short.1,l,rfl⟩
      obtain ⟨rfl,rfl,_,rfl⟩ := a.compare e (w.window f)
      exact ⟨w,by rw [inject,if_neg (by decide),Zero.unpack f d.short.1 l];exact d⟩
    | four f g d l =>
      have b := marked f g d.short l
      have z := (a.compare e (b.window e (four_lt b) le_rfl).1).2.2.1;omega
    | lower f g d l v u =>
      have b := marked f g d.short l
      obtain ⟨_,_,l0,u0⟩ := point b.limit b.short.2.2 v.short.1 u
      have z := (a.compare e (b.window e l0 u0.le).1).2.2.1;omega
  rintro ⟨g,d⟩
  obtain ⟨_,h,u,_⟩ := g.read a.roof
  exact ⟨K,by rw [u];exact .power a.roof d h⟩

end R5Series.Figure.Gate.Fall
