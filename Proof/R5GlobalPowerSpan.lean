import R5GlobalReduction

/-! 在高位种子和下一个 ε 点之间，将局部指数从列二平移到列四。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Power
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (align)
open R5Series.Figure.Nest (Real cut_map cut_flip move_map)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {K x a : ℕ} {h : Addr}

structure Span (K : ℕ) (A B : Table) : Prop where
  real : Real A
  image : Real B
  len : A.n+4 = B.n+2
  base : A.take 2 = R5Series.base (K+2)
  front : B.take 4 = (beginAt (K+2)).take 4
  fromA : Attached A 0 2
  fromB : Attached B 0 2
  inside : Attached B 2 4
  forward : Maps 2 4 A B A.n
  back : Maps 4 2 B A B.n

namespace Span

theorem left (s : Span K A B) : Cross A 2 4 := fun ⦃_ _ _⦄ l u t =>
  ⟨((s.fromA (Nat.zero_le _) l u (bound t)).mp t).1,by decide⟩

theorem right (s : Span K A B) : Cross B 4 2 := by
  intro g i j l u t
  rcases lt_or_ge i 2 with m|m
  · exact ⟨((s.fromB (Nat.zero_le _) m (by omega) (bound t)).mp t).1,by decide⟩
  exact ⟨((s.inside m l u (bound t)).mp t).1,by decide⟩

theorem take (s : Span K A B) (w : A.n = x+1) (l : 2 ≤ x) :
    Span K (A.take x) (B.take (mv 2 4 x)) := by
  have u := s.len
  exact ⟨s.real.take _,s.image.take _,by rw [take_n,take_n];unfold mv;split <;> omega,
    by rw [take_take _ l,s.base],by rw [take_take _ (mv_ge l),s.front],s.fromA.take _,
    s.fromB.take _,s.inside.take _,cut_map s.forward _,cut_flip s.back l⟩

theorem copy (s : Span K A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) (n : ℕ) :
    ∃ D, Span K (term p n) D := by
  obtain ⟨q,_⟩ := align s.left s.right s.len w s.forward s.back p l
  have u := s.len
  have z := p.left
  have ea := mv_ge (e:=4) l
  have t : B.n = mv 2 4 x + 1 := by unfold mv;split <;> omega
  have d : mv 2 4 x - mv 2 4 a = x-a := by unfold mv;split_ifs <;> omega
  exact ⟨_,s.real.copy w p n,s.image.copy t q n,
    by rw [term_n,term_n,border,border,d];unfold mv;split <;> omega,
    by rw [term_cut _ _ (l.trans z.le),s.base],by rw [term_cut _ _ (ea.trans q.left.le),s.front],
    s.fromA.next p l _,s.fromB.next q (by omega) _,s.inside.next q ea n,
    Maps.child s.left s.forward p l q n,
    move_map s.right s.back q ea p (mv_cancel (l.trans z.le)) (back_addr s.left l p.bit) (mv_cancel l) n⟩

theorem descend (s : Span K A B) {o : Ordinal.{0}} (l : o ≤ wt 2 A) :
    ∃ C D, Span K C D ∧ wt 2 C = o := by
  induction A using (wf 2).induction generalizing B with
  | h A ih =>
    rcases l.eq_or_lt with e|l
    · exact ⟨A,B,s,e.symm⟩
    have u : ∃ T, Edge 2 T A ∧ o ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    obtain ⟨T,e,k⟩ := u
    have t : ∃ D, Span K T D := by
      cases e with
      | take w l => exact ⟨_,s.take w l⟩
      | copy w p l a b => rw [term_eq p a b];exact s.copy w p l _
    obtain ⟨_,a⟩ := t
    exact ih _ e a k

theorem seed (K n : ℕ) : let p := begin_peak (by omega : 1 ≤ K+2)
    Span K (term p n) (term p (n+1)) := by
  let v : 1 ≤ K+2 := by omega
  let p := begin_peak v
  have r : Real (beginAt (K+2)) := ⟨_,rfl⟩
  have c : Cross (term p n) 2 4 := fun ⦃_ _ _⦄ l u t =>
    ⟨((begin_low v).next p le_rfl n l u t).1,by decide⟩
  have d : Cross (term p (n+1)) 4 2 := by
    intro g i j l u t
    rcases lt_or_ge i 2 with m|m
    · exact ⟨((begin_low v).next p le_rfl _ m (by omega) t).1,by decide⟩
    exact ⟨((begin_seam v m).mp (first_link p u l t m)).1,by decide⟩
  refine ⟨r.copy (begin_n v) p _,r.copy (begin_n v) p _,by rw [term_n,term_n,border,border,Nat.succ_mul];omega,
    by rw [term_cut _ _ (by decide),begin2 v],term_cut p _ le_rfl,(begin_attach _).next p le_rfl _,
    (begin_attach _).next p le_rfl _,?_,?_,?_⟩
  · intro h i j l u z b
    refine ⟨fun t => (begin_seam v l).mp (first_link p z u t l),?_⟩
    rintro ⟨rfl,rfl⟩
    exact links p (by decide) ((begin_seam v le_rfl).mpr ⟨rfl,rfl⟩) (begin_chain v) _ (by omega) b
  · intro g i j s w u
    rw [mv_shift (by decide : 2 ≤ 4) s,mv_shift (by decide : 2 ≤ 4) (s.trans (lt u).le),
      mv_slide c u s (by decide)]
    exact (periodic p n).carry w u
  intro g i j s w u
  apply (periodic p n).reflect
  · rw [term_n] at w ⊢;unfold border at *;rw [Nat.succ_mul] at w;unfold mv;split <;> omega
  rw [mv_unshift (by decide : 2 ≤ 4) s,mv_unshift (by decide : 2 ≤ 4) (s.trans (lt u).le),
    mv_slide_rev d u s (by decide)]
  exact u

theorem rank (s : Span K A B) : wt 0 B = OmegaY.PTO.b (K+2) * ω ^ wt 0 A := by
  have v : 1 ≤ K+2 := by omega
  have b : B.take 2 = R5Series.base (K+2) := by
    rw [← take_take _ (by decide : 2 ≤ 4),s.front,take_take _ (by decide),begin2 v]
  have t : wt 0 (R5Series.base (K+2)) = OmegaY.PTO.b (K+2) := R5Series.core _
  have c : Cross B 2 1 := fun ⦃_ _ _⦄ l a u => ⟨((s.fromB (Nat.zero_le _) l a (bound u)).mp u).1,by decide⟩
  rw [wt_power (cross_zero _ _) (by decide : 0 < 2) s.fromB,b,t,
    wt_power c
      (by decide : 2 < 4) s.inside,s.front,begin4 v,lifted v,
    ← shifted s.left s.right s.len s.forward s.back,wt_power (cross_zero _ _) (by decide : 0 < 2) s.fromA,s.base,t]

end Span
end
end R5Global.Power
