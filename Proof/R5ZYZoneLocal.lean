import R5ZYZonePredict
/-! 推广 R5ZThinLocal。去偏移与反向复原均保持片内返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
open R5Z.Failure (Local)
theorem lex_slices (f : Slice (code s) (code t) e P) (g : Slice (code u) (code v) e P)
    (l₀ : b < e) (pb : P b) (top : ∀ i, P i → i ≤ b) (bias : num v.val b = m+1)
    (m : Same (code t) (code v) e) : t.val < v.val ↔ s.val < u.val := by
  have k := f.width
  have q := g.width
  have t0 := f.length
  have v0 := g.length
  have eq : Dynamics.take t e = Dynamics.take v e := code_injective (by
    rw [code_take,code_take];exact m.cuts k q)
  have eq' : t.val.take e = v.val.take e := congrArg Subtype.val eq
  rw [code_n,code_n,len,len] at t0 v0
  rw [code_n,len] at k q
  have se : s.val ≠ [] := by intro a;rw [a,List.length_nil] at t0;omega
  have ue : u.val ≠ [] := by intro a;rw [a,List.length_nil] at v0;omega
  obtain ⟨l,d,_⟩ := s.property.resolve_left se
  obtain ⟨w,y,_⟩ := u.property.resolve_left ue
  conv => lhs;lhs;rw [← List.take_append_drop e t.val]
  conv => lhs;rhs;rw [← List.take_append_drop e v.val]
  have q₀ := same_num m k q l₀
  rw [eq',R5Z.Thin.lex_left,f.word l₀ pb top (q₀.trans bias),g.word l₀ pb top bias,R5Z.Thin.lex_shift,d,y]
  simp

theorem Slice.fails (f : Slice (code s) (code t) e P) (l₀ : b < e) (pb : P b) (top : ∀ i, P i → i ≤ b) (bias : num t.val b = m+1)
    (l : 1 ≤ r) (k : 0 < L) (y : r+L < (code s).n) (m : (code s).Return r (r+L)) :
    (∃ j, (code s).Over r L j) ↔ ∃ j, (code t).Over (mv 1 e r) L j := by
  have b' := f.length
  have u := attached_foot f.low (by omega)
  have v := mv_ge (e:=e) l
  have z : mv 1 e r+L < (code t).n := by unfold mv;split <;> omega
  have m' := transport_return u f.toFooting b' f.fwd f.rev l y m
  obtain ⟨x,p⟩ := prediction (code_order _) k y m
  obtain ⟨w,q⟩ := prediction (code_order _) k z m'
  have d := f.pos
  rw [p.fails,q.fails,lex_slices (f.predict l p q) f l₀ pb top bias (q.pre.restrict (by omega))]

theorem Slice.local_iff (f : Slice (code s) (code t) e P) (l₀ : b < e) (pb : P b) (top : ∀ i, P i → i ≤ b) (bias : num t.val b = m+1) :
    Local (code t) e ↔ Letter.Relative s := by
  have b' := f.length
  have u := attached_foot f.low (by have := f.width;omega)
  constructor
  · intro z r L j l y
    have v := y.bound_end
    have k := y.start
    obtain ⟨j',w⟩ := (f.fails l₀ pb top bias l y.width (by omega) (R5Z.Thin.over_return y)).mp ⟨_,y⟩
    exact z (mv_ge l) w
  intro z r L j l y
  have v := y.bound_end
  have k := y.start
  have g := mv_ge (e:=1) l
  have m := transport_return f.toFooting u b'.symm f.rev f.fwd l (by omega) (R5Z.Thin.over_return y)
  have eq : mv e 1 r+L < (code s).n := by unfold mv;split <;> omega
  have p := f.fails l₀ pb top bias g y.width eq m
  rw [mv_cancel l] at p
  obtain ⟨_,w⟩ := p.mpr ⟨j,y⟩
  exact z g w


end R5ZYZone
