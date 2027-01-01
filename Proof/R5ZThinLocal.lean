import R5ZThinPredict

/-! 内部返回双向运输。比较的双方都是原生数词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open Failure (Local)
variable {s t u v : Expr} {e b r j L : ℕ} {A : Table}

theorem lex_left (w a b : List ℕ) : w ++ a < w ++ b ↔ a < b := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih]

theorem lex_shift (b : ℕ) (u v : List ℕ) : u.map (· + b) < v.map (· + b) ↔ u < v := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons x u ih => cases v <;> simp [List.cons_lt_cons_iff,ih]

theorem lex_slices (f : Slice (code s) (code t) e b) (g : Slice (code u) (code v) e b)
    (h : b ≤ 1) (a : Attached (code t) 0 1) (c : Attached (code v) 0 1)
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
  rw [eq',lex_left,f.word h a,g.word h c,lex_shift,d,y]
  simp

theorem over_return (y : A.Over r L j) : A.Return r (r+L) :=
  fun ⦃_ _⦄ k => (y.prior.late y.start le_rfl k).symm

theorem Slice.fails (f : Slice (code s) (code t) e b) (h : b ≤ 1) (a : Attached (code t) 0 1)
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
  have c := foot_attached (q.foot (attached_foot a (by omega)) (by omega))
  rw [p.fails,q.fails,lex_slices (f.predict l p q) f h c a (q.pre.restrict (by omega))]

theorem Slice.local_iff (f : Slice (code s) (code t) e b) (h : b ≤ 1) (a : Attached (code t) 0 1) :
    Local (code t) e ↔ Letter.Relative s := by
  have b' := f.length
  have u := attached_foot f.low (by have := f.width;omega)
  constructor
  · intro z r L j l y
    have v := y.bound_end
    have k := y.start
    obtain ⟨j',w⟩ := (f.fails h a l y.width (by omega) (over_return y)).mp ⟨_,y⟩
    exact z (mv_ge l) w
  intro z r L j l y
  have v := y.bound_end
  have k := y.start
  have g := mv_ge (e:=1) l
  have m := transport_return f.toFooting u b'.symm f.rev f.fwd l (by omega) (over_return y)
  have eq : mv e 1 r+L < (code s).n := by unfold mv;split <;> omega
  have p := f.fails h a g y.width eq m
  rw [mv_cancel l] at p
  obtain ⟨_,w⟩ := p.mpr ⟨j,y⟩
  exact z g w

theorem local_before (w : t.val = join s u b) (z : Letter.Relative t) : Letter.Relative s := by
  intro r L j l y
  have f := y.bound_end
  rw [← join_take w] at f y
  rw [take_n] at f
  exact z l (y.change ((take_same _ _).symm.restrict (by omega)))
end R5Z.Thin
