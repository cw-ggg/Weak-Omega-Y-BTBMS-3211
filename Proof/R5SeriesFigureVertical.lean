import R5SeriesFigureActive

/-! 单出口就在基列时，内部秩代入幂式。平移保持外层附件和原位指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Layer (After)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B C D : Table} {K d e r i j x a n b m y : ℕ} {h g : Addr}

structure Vertical (K e : ℕ) (C A B : Table) : Prop where
  real : Real A
  image : Real B
  lower : 2 ≤ A.n
  len : A.n+e = B.n+2
  base : A.take 2 = R5Series.base (K+2)
  front : 2 < A.n → B.take (e+1) = C
  attached : Attached A 0 2
  attached' : Attached B 0 2
  wide : 2 < e
  exit : Attached B 2 e
  forward : Maps 2 e A B A.n
  back : Maps e 2 B A B.n

namespace Vertical

theorem left (b : Vertical K e C A B) : Cross A 2 e := by
  intro h i j l v u
  exact ⟨((b.attached (Nat.zero_le _) l v (bound u)).mp u).1,
    Nat.zero_lt_two.trans (b.wide)⟩

theorem right (b : Vertical K e C A B) : Cross B e 2 :=
  by
    intro h i j l v u
    rcases lt_or_ge i 2 with a|a
    · exact ⟨((b.attached' (Nat.zero_le _) a (b.wide.le.trans v) (bound u)).mp u).1,by decide⟩
    exact ⟨((b.exit a l v (bound u)).mp u).1,by decide⟩

theorem rank (b : Vertical K e C A B) : wt 2 A = wt e B :=
  shifted b.left b.right b.len b.forward b.back

theorem take (b : Vertical K e C A B) (w : A.n = x+1) (l : 2 ≤ x) :
    Vertical K e C (A.take x) (B.take (mv 2 e x)) := by
  have y := b.len
  have u := b.wide
  exact ⟨b.real.take _,b.image.take _,by rw [take_n];omega,
    by rw [take_n,take_n];unfold mv;split <;> omega,
    by rw [take_take _ l,b.base],by intro m; rw [take_n] at m; rw [take_take _ (by unfold mv;split <;> omega),b.front (by omega)],
    b.attached.take _,b.attached'.take _,b.wide,b.exit.take _,cut_map b.forward _,cut_flip b.back l⟩

theorem copy (b : Vertical K e C A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) (n : ℕ) :
    ∃ D, Vertical K e C (term p n) D := by
  obtain ⟨q,_⟩ := Affine.align b.left b.right b.len w b.forward b.back p l
  have u := b.len
  have z := p.left
  have ea := mv_ge (e:=e) l
  have g := b.wide
  have t : B.n = mv 2 e x + 1 := by unfold mv;split <;> omega
  have d : mv 2 e x - mv 2 e a = x-a := by unfold mv;split_ifs <;> omega
  exact ⟨_,b.real.copy w p n,b.image.copy t q n,
    by rw [term_n];exact (l.trans z.le).trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,d];unfold mv;split <;> omega,
    by rw [term_cut _ _ (l.trans z.le),b.base],by intro _; rw [term_cut _ _ (ea.trans_lt q.left),b.front (by omega)],
    b.attached.next p l n,b.attached'.next q (g.le.trans ea) n,b.wide,b.exit.next q ea n,
    Maps.child b.left b.forward p l q n,
    move_map b.right b.back q ea p (mv_cancel (l.trans z.le)) (back_addr b.left l p.bit) (mv_cancel l) n⟩

theorem descend (b : Vertical K e C A B) {o : Ordinal.{0}} (l : o ≤ wt 2 A) :
    ∃ A' B', Vertical K e C A' B' ∧ wt 2 A' = o := by
  induction A using (wf 2).induction generalizing B with
  | h A ih =>
    rcases l.eq_or_lt with l|l
    · exact ⟨A,B,b,l.symm⟩
    obtain ⟨T,k,q⟩ : ∃ T, Edge 2 T A ∧ o ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have u : ∃ D, Vertical K e C T D := by
      cases k with
      | take w l => exact ⟨_,b.take w l⟩
      | copy w p l t h =>
        rw [term_eq p t h]
        exact b.copy w p l _
    obtain ⟨D,g⟩ := u
    exact ih T k g q

end Vertical

variable {v u : GeneratedExpr} {z : R5WReselectReview.Cut}
open R5TriProbe (R)
theorem Vertical.receive (b : Vertical K e C A B) (l : Inner K v z)
    (t : R z ≤ wt 2 A) : ∃ u, Vertical K e C (board v) (board u) := by
  obtain ⟨D,E,f,h⟩ := b.descend t
  obtain ⟨u,rfl⟩ := f.image
  obtain ⟨w,rfl⟩ := f.real
  rw [l.determined f.attached f.base h] at f
  exact ⟨_,f⟩

end
end R5Series.Figure.Nest
