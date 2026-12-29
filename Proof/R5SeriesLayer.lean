import R5SeriesSixMatch

/-! 公开列只用前两行，封闭段只记录一个出口及内部秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Layer
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {e r x n a i j k : ℕ} {h g : Addr}

structure EndPoint (A : Table) (e r : ℕ) : Prop where
  mark : A.Peak e (bare 2 0) 2
  lower : 2 ≤ r
  site : mark.down G r e
  bound : ∀ {h i}, 2 ≤ i → mark.down h i e → h = G ∧ i ≤ r

structure After (A : Table) (e r : ℕ) : Prop where
  root : 2 < r
  early : r < e
  site : ∀ {j}, e ≤ j → j < A.n → A G r j
  limit : ∀ {g i j}, i < e → e ≤ j → A g i j → g = G ∧ i ≤ r

theorem After.cross (s : After A e r) : Cross A e 1 :=
  fun ⦃_ _ _⦄ l u z => ⟨(s.limit l u z).1,Nat.one_pos⟩

theorem After.take (s : After A e r) (x : ℕ) : After (A.take x) e r :=
  ⟨s.root,s.early,fun h u => take_bit.mpr
    ⟨(lt_min_iff.mp u).1,s.site h (lt_min_iff.mp u).2⟩,fun l z u => s.limit l z (take_bit.mp u).2⟩

theorem After.next (s : After A e r) (p : A.Peak x h a) (l : e ≤ a) (n : ℕ) :
    After (term p n) e r := by
  refine ⟨s.root,s.early,?_,?_⟩
  · intro j y t
    obtain ⟨i,b,v,z⟩ := inherited p l y (t.trans_eq (term_n p n))
    exact (z s.early).mpr (s.site b (v.trans p.bound))
  intro g i j y b c
  obtain ⟨k,w,_,t⟩ := inherited p l b ((bound c).trans_eq (term_n _ _))
  exact s.limit y w ((t y).mp c)

theorem After.reach (v : After A e r) (size : e ≤ A.n) {o : Ordinal.{0}} (t : o ≤ wt e A) :
    ∃ B, After B e r ∧ e ≤ B.n ∧ B.take e = A.take e ∧ wt e B = o ∧
      wt 2 B ≤ wt 2 A ∧ (o < wt e A → wt 2 B < wt 2 A) := by
  induction A using (wf e).induction with
  | h A ih =>
    rcases t.eq_or_lt with u|l
    · exact ⟨A,v,size,rfl,u.symm,le_rfl,fun b => (b.ne u).elim⟩
    have f : ∃ C, Edge e C A ∧ o ≤ wt e C := by
      by_contra! bad
      exact l.not_ge (wt_le bad)
    obtain ⟨C,k,m⟩ := f
    have z : After C e r ∧ e ≤ C.n ∧ C.take e = A.take e ∧ Edge 2 C A := by
      have d := v.root.trans v.early
      cases k with
      | take w u => exact ⟨v.take _,le_min u size,take_take _ u,.take w (by omega)⟩
      | copy w p u b a =>
        rw [term_eq p b a]
        have h := u.trans p.left.le
        exact ⟨v.next p u _,by rw [term_n];exact h.trans (border_ge _ _ _),
          term_cut _ _ h,term_step p w (by omega) _⟩
    obtain ⟨B,u,m',b',c,h,_⟩ := ih _ k z.1 z.2.1 m
    exact ⟨B,u,m',b'.trans z.2.2.1,c,h.trans (lt_wt z.2.2.2).le,fun _ => h.trans_lt (lt_wt z.2.2.2)⟩

theorem After.succ (v : After A e r) {o : Ordinal.{0}} (t : wt e A = Order.succ o) :
    ∃ x, e ≤ x ∧ A.n = x+1 ∧ wt e (A.take x) = o ∧ A.Peak x G r := by
  have z : e < A.n := lt_of_not_ge fun k => by rw [wt_empty k] at t;exact (zero_le.trans_lt (Order.lt_succ _)).ne t
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.n ≠ 0)
  have l : e ≤ x := by omega
  have b : ∀ {g i}, e ≤ i → ¬ A g i x := by
    intro g i u c
    obtain ⟨h,a,p⟩ := (split_last A x).resolve_left (fun f => f c)
    have v := v.cross.active p u c
    have h : wt e A ≤ o := by
      rw [wt_limit p w v];apply Ordinal.iSup_le
      intro n;exact Order.lt_succ_iff.mp ((lt_wt (term_step p w v n)).trans_eq t)
    exact (Order.lt_succ _).not_ge (t.ge.trans h)
  rw [wt_blank w l b] at t
  refine ⟨x,l,w,Order.succ_injective t,v.site l (by omega),?_⟩
  intro g i c
  obtain ⟨m,p⟩ := v.limit (lt_of_not_ge fun u => b u c) l c
  exact ⟨m.le,fun _ => p⟩

end
end R5Series.Layer
