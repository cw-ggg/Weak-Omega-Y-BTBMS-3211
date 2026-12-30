import R5GlobalLevelTest

/-! 第 2 列起的无交叉局部平移。两表仍有从第 0 列的共同挂接。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Exponents
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (align)
open R5Series.Figure.Nest (Real cut_map cut_flip move_map)
open R5Global.Level (Slice)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B C : Table} {K x a d : ℕ} {h : Addr}

structure Shift (K d : ℕ) (C A B : Table) : Prop where
  source : Slice K A
  target : Slice K B
  wide : 2 ≤ d
  len : A.n + d = B.n + 2
  head : B.take d = C
  gap : Separate B 2 d
  up : Maps 2 d A B A.n
  back : Maps d 2 B A B.n

namespace Shift

theorem cut (v : Slice K A) (l : 2 ≤ x) : Slice K (A.take x) :=
  ⟨v.real.take _,by rw [take_take _ l,v.base],v.attached.take _⟩

theorem term_slice (v : Slice K A) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) (n : ℕ) :
    Slice K (term p n) := ⟨v.real.copy w p n,by rw [term_cut _ _ (l.trans p.left.le),v.base],
      v.attached.next p l _⟩

theorem left (s : Shift K d C A B) : Cross A 2 d := s.source.cross (by have := s.wide;omega)

theorem right (s : Shift K d C A B) : Cross B d 2 := by
  intro g i j l u t
  rcases lt_or_ge i 2 with m|m
  · exact s.target.cross (by decide) m (s.wide.trans u) t
  exact (s.gap m l u t).elim

theorem rank (s : Shift K d C A B) : wt 2 B = wt 2 C + wt 2 A := by
  rw [wt_add (s.target.cross (by decide)) s.wide s.gap,s.head,
    ← shifted s.left s.right s.len s.up s.back]

theorem take (s : Shift K d C A B) (l : 2 ≤ x) :
    Shift K d C (A.take x) (B.take (mv 2 d x)) := by
  have u := s.len
  refine ⟨cut s.source l,cut s.target (s.wide.trans (mv_ge l)),s.wide,
    by rw [take_n,take_n];unfold mv;split <;> omega,
    by rw [take_take _ (mv_ge l),s.head],?_,cut_map s.up _,cut_flip s.back l⟩
  exact fun ⦃_ _ _⦄ a b c e => s.gap a b c (take_bit.mp e).2

theorem copy (s : Shift K d C A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) (n : ℕ) :
    ∃ D, Shift K d C (term p n) D := by
  obtain ⟨q,_⟩ := align s.left s.right s.len w s.up s.back p l
  have u := s.len
  have z := p.left
  have da := mv_ge (e:=d) l
  have t : B.n = mv 2 d x + 1 := by unfold mv;split <;> omega
  have v : mv 2 d x - mv 2 d a = x-a := by unfold mv;split_ifs <;> omega
  refine ⟨_,term_slice s.source w p l n,term_slice s.target t q (s.wide.trans da) n,s.wide,
    by rw [term_n,term_n,border,border,v];unfold mv;split <;> omega,
    by rw [term_cut _ _ (da.trans q.left.le),s.head],?_,Maps.child s.left s.up p l q n,
    move_map s.right s.back q da p (mv_cancel (l.trans z.le)) (back_addr s.left l p.bit) (mv_cancel l) n⟩
  intro g i j r k m b
  obtain ⟨_,f,_,e⟩ := inherited q da m ((bound b).trans_eq (term_n q n))
  exact s.gap r k f ((e k).mp b)

theorem descend (s : Shift K d C A B) {o : Ordinal.{0}} (l : o ≤ wt 2 A) :
    ∃ D E, Shift K d C D E ∧ wt 2 D = o := by
  induction A using (wf 2).induction generalizing B with
  | h A ih =>
    rcases l.eq_or_lt with e|l
    · exact ⟨A,B,s,e.symm⟩
    obtain ⟨T,e,k⟩ : ∃ T, Edge 2 T A ∧ o ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have t : ∃ D, Shift K d C T D := by
      cases e with
      | take w l => exact ⟨_,s.take l⟩
      | copy w p l a b => rw [term_eq p a b];exact s.copy w p l _
    obtain ⟨_,a⟩ := t
    exact ih _ e a k

theorem seed (v : Slice K A) (w : A.n = d+1) (p : A.Peak d G 2) (n : ℕ) :
    Shift K d (A.take d) (term p n) (term p (n+1)) := by
  have l := p.left.le
  have sep : Separate (term p (n+1)) 2 d := by
    intro g i j a b m t
    obtain ⟨s,u⟩ := (p.right_iff a).mp (first_link p m b t a)
    exact u.not_ge (minG s)
  have s := term_slice v w p le_rfl n
  have z := term_slice v w p le_rfl (n+1)
  have c : Cross (term p n) 2 d := s.cross (by omega)
  have e : Cross (term p (n+1)) d 2 := by
    intro g i j r q b
    rcases lt_or_ge i 2 with a|a
    · exact z.cross (by decide) a (l.trans q) b
    exact (sep a r q b).elim
  refine ⟨s,z,l,by rw [term_n,term_n,border,border,Nat.succ_mul];omega,
    term_cut _ _ le_rfl,sep,?_,?_⟩
  · intro g i j r q b
    rw [mv_shift l r,mv_shift l (r.trans (lt b).le),mv_slide c b r l]
    exact (periodic p n).carry q b
  intro g i j r q b
  apply (periodic p n).reflect
  · rw [term_n] at q ⊢;unfold border at *;rw [Nat.succ_mul] at q;unfold mv;split <;> omega
  rw [mv_unshift l r,mv_unshift l (r.trans (lt b).le),mv_slide_rev e b r l]
  exact b

end Shift
end
end R5Global.Exponents
