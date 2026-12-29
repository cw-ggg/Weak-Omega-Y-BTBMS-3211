import R5SeriesRepeat

/-! 无内部交叉边时的加法，最低地址切割的有限重复与极限。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {d e x a n i j : ℕ} {h g : Addr}

theorem term_cut (p : A.Peak x h a) (n : ℕ) (s : e ≤ x) : (term p n).take e = A.take e :=
  take_eq (((term_pre p n).restrict s).trans (take_same _ _).symm)
    (by rw [term_n];exact s.trans (border_ge _ _ _)) (Nat.min_eq_left (s.trans p.bound.le))

def Separate (A : Table) (d e : ℕ) :=
  ∀ ⦃h i j⦄, d ≤ i → i < e → e ≤ j → ¬ A h i j

theorem active_or (A : Table) (d x : ℕ) : (∀ {g i}, d ≤ i → ¬ A g i x) ∨
    ∃ g i, d ≤ i ∧ A g i x := by
  by_cases a : ∃ g i, d ≤ i ∧ A g i x
  · exact .inr a
  exact .inl fun u v => a ⟨_,_,u,v⟩

theorem wt_add (c : Cross A d 1) (l : d ≤ e) (z : Separate A d e) :
    wt d A = wt d (A.take e) + wt e A := by
  induction A using (wf e).induction with
  | h A ih =>
    rcases le_or_gt A.n e with y|y
    · rw [take_long y,wt_empty y,add_zero]
    obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt y))
    have xe : e ≤ x := by omega
    rcases active_or A e x with b|⟨g,i,s,t⟩
    · have b' : ∀ {g i}, d ≤ i → ¬ A g i x := by
        intro g i r v
        rcases lt_or_ge i e with a|a
        · exact z r a xe v
        exact b a v
      rw [wt_blank w (l.trans xe) b',wt_blank w xe b,
        ih _ (.take w xe) (c.take x) (fun ⦃_ _ _⦄ u v q m => z u v q (take_bit.mp m).2),
        take_take _ xe,Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
    obtain ⟨h,a,p⟩ := (split_last A x).resolve_left (fun b => b t)
    have ae : e ≤ a := by
      rcases lt_or_ge a e with r|r
      · exact (z (c.active p (l.trans s) t) r xe p.bit).elim
      exact r
    rw [wt_limit p w (l.trans ae),wt_limit p w ae,(isNormal_add_right _).map_iSup bddAbove_of_small]
    apply congrArg iSup
    funext n
    have q : Separate (term p n) d e := by
      intro g i j v k m b
      obtain ⟨r,u,_,a'⟩ := inherited p ae m ((bound b).trans_eq (term_n p n))
      exact z v k u ((a' k).mp b)
    rw [ih _ (term_step p w ae n) (c.next p (l.trans ae) n) q,term_cut p n xe]

theorem wt_repeat (p : A.Peak x G a) (c : Cross A a 1) (n : ℕ) :
    wt a (term p n) = wt a (A.take x) * (↑n+1) := by
  have l := p.left
  have no {g i} (s : a ≤ i) (v : p.down g i x) : False :=
    let b := (p.right_iff s).mp v; b.2.not_ge (minG b.1)
  induction n with
  | zero => simp [term_zero]
  | succ n ih =>
    have z : Separate (term p (n+1)) a x := fun ⦃_ _ _⦄ s u y t => no s (first_link p y u t s)
    rw [wt_add (c.next p le_rfl _) l.le z,term_cut p _ le_rfl,
      shift_rank p n c (fun u v => (no u v).elim),ih,Nat.cast_succ]
    have t : 1 + ((n : Ordinal)+1) = (n+1 : Ordinal)+1 := by
      rw [← add_assoc,← Nat.cast_one,← Nat.cast_add,Nat.add_comm,Nat.cast_add]
    rw [← t,mul_add _ 1 _,mul_one]

theorem wt_single (p : A.Peak x G a) (w : A.n = x+1) (c : Cross A a 1) :
    wt a A = wt a (A.take x) * ω := by
  have t := wt_pos (d:=a) (A:=A.take x) (by rw [take_n,w];have := p.left;omega)
  rw [wt_limit p w le_rfl,← Ordinal.iSup_natCast,(isNormal_mul_right t).map_iSup bddAbove_of_small]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    rw [wt_repeat p c,← Nat.cast_succ]
    exact Ordinal.le_iSup _ (n+1)
  apply Ordinal.iSup_le
  intro n
  apply le_trans _ (Ordinal.le_iSup _ n)
  rw [wt_repeat p c]
  exact (isNormal_mul_right t).monotone (self_le_add_right _ _)

end
end R5Series
