import R5SeriesFigureFast

/-! 不限步数地同步下降。将任何较小的活动段秩送入另一真实生成词的单出口区间。 -/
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

def Real (A : Table) := ∃ y, board y = A

theorem Real.take (u : Real A) (x : ℕ) : Real (A.take x) := by
  obtain ⟨y,rfl⟩ := u
  let z : GeneratedExpr := ⟨OmegaY.Expansion.Dynamics.take y.val x,by
    obtain ⟨m,a⟩ := y.property
    exact ⟨m,a.trans (OmegaY.Expansion.Dynamics.path_take _ _)⟩⟩
  exact ⟨z,code_take y.val x⟩

theorem Real.copy (u : Real A) (w : A.n = x+1) (p : A.Peak x h a) (n : ℕ) : Real (term p n) := by
  obtain ⟨y,rfl⟩ := u
  exact ⟨_,native y w p n⟩

theorem cut_map (f : Maps d e A B A.n) (x : ℕ) :
    Maps d e (A.take x) (B.take (mv d e x)) (A.take x).n := by
  intro h i j m _ v
  obtain ⟨t,p⟩ := take_bit.mp v
  exact take_bit.mpr ⟨(mv_inc (m.trans (lt p).le)).mpr t,f m (bound p) p⟩

theorem cut_flip (f : Maps e d B A B.n) (l : d ≤ x) :
    Maps e d (B.take (mv d e x)) (A.take x) (B.take (mv d e x)).n := by
  have t := cut_map f (mv d e x)
  rw [mv_cancel l] at t;exact t

theorem move_map (c : Cross A d e) (v : Maps d e A B A.n) (p : A.Peak x h a)
    (l : d ≤ a) (q : B.Peak y g b) (X : mv d e x = y) (H : h.map (mv d e) = g)
    (L : mv d e a = b) (n : ℕ) : Maps d e (term p n) (term q n) (term p n).n := by
  subst y g b
  exact Maps.child c v p l q n

structure Bridge (K e r : ℕ) (C A B : Table) : Prop where
  real : Real A
  image : Real B
  lower : 2 ≤ A.n
  len : A.n+e = B.n+2
  base : A.take 2 = R5Series.base (K+2)
  front : 2 < A.n → B.take (e+1) = C
  attached : Attached A 0 2
  attached' : Attached B 0 2
  exit : After B e r
  forward : Maps 2 e A B A.n
  back : Maps e 2 B A B.n

namespace Bridge

theorem left (b : Bridge K e r C A B) : Cross A 2 e := by
  intro h i j l v u
  exact ⟨((b.attached (Nat.zero_le _) l v (bound u)).mp u).1,
    Nat.zero_lt_two.trans (b.exit.root.trans b.exit.early)⟩

theorem right (b : Bridge K e r C A B) : Cross B e 2 :=
  fun ⦃_ _ _⦄ l v u => ⟨(b.exit.limit l v u).1,by decide⟩

theorem rank (b : Bridge K e r C A B) : wt 2 A = wt e B :=
  shifted b.left b.right b.len b.forward b.back

theorem take (b : Bridge K e r C A B) (w : A.n = x+1) (l : 2 ≤ x) :
    Bridge K e r C (A.take x) (B.take (mv 2 e x)) := by
  have y := b.len
  have u := b.exit.root.trans b.exit.early
  exact ⟨b.real.take _,b.image.take _,by rw [take_n];omega,
    by rw [take_n,take_n];unfold mv;split <;> omega,
    by rw [take_take _ l,b.base],by intro m; rw [take_n] at m; rw [take_take _ (by unfold mv;split <;> omega),b.front (by omega)],
    b.attached.take _,b.attached'.take _,b.exit.take _,cut_map b.forward _,cut_flip b.back l⟩

theorem copy (b : Bridge K e r C A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) (n : ℕ) :
    ∃ D, Bridge K e r C (term p n) D := by
  obtain ⟨q,_⟩ := Affine.align b.left b.right b.len w b.forward b.back p l
  have u := b.len
  have z := p.left
  have ea := mv_ge (e:=e) l
  have g := b.exit.root.trans b.exit.early
  have t : B.n = mv 2 e x + 1 := by unfold mv;split <;> omega
  have d : mv 2 e x - mv 2 e a = x-a := by unfold mv;split_ifs <;> omega
  exact ⟨_,b.real.copy w p n,b.image.copy t q n,
    by rw [term_n];exact (l.trans z.le).trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,d];unfold mv;split <;> omega,
    by rw [term_cut _ _ (l.trans z.le),b.base],by intro _; rw [term_cut _ _ (ea.trans_lt q.left),b.front (by omega)],
    b.attached.next p l n,b.attached'.next q (g.le.trans ea) n,b.exit.next q ea n,
    Maps.child b.left b.forward p l q n,
    move_map b.right b.back q ea p (mv_cancel (l.trans z.le)) (back_addr b.left l p.bit) (mv_cancel l) n⟩

theorem descend (b : Bridge K e r C A B) {o : Ordinal.{0}} (l : o ≤ wt 2 A) :
    ∃ A' B', Bridge K e r C A' B' ∧ wt 2 A' = o := by
  induction A using (wf 2).induction generalizing B with
  | h A ih =>
    rcases l.eq_or_lt with l|l
    · exact ⟨A,B,b,l.symm⟩
    obtain ⟨T,k,q⟩ : ∃ T, Edge 2 T A ∧ o ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have u : ∃ D, Bridge K e r C T D := by
      cases k with
      | take w l => exact ⟨_,b.take w l⟩
      | copy w p l t h =>
        rw [term_eq p t h]
        exact b.copy w p l _
    obtain ⟨D,g⟩ := u
    exact ih T k g q

end Bridge
end
end R5Series.Figure.Nest
