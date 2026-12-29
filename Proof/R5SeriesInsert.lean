import R5SeriesLayer

/-! 在 G 控制的复制中保存较低的公开列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Layer
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {e r x n a i j k d : ℕ} {h g : Addr}

structure Insert (A B : Table) (a d : ℕ) : Prop where
  base : 2 < a
  length : B.n = A.n + d
  move : Slide A B a d A.n
  gap : ∀ {h i j}, a ≤ i → i < a+d → a+d ≤ j → ¬B h i j

theorem insertion (p : A.Peak x G a) (z : 2 < a) (n : ℕ) :
    Insert (term p n) (term p (n+1)) a (x-a) := by
  have w := p.left
  refine ⟨z,by rw [term_n,term_n,border,border,Nat.succ_mul];omega,periodic p n,?_⟩
  intro h i j k u v;exact Gate.gap (by omega) k (by omega)

theorem Insert.pre (t : Insert A B a d) (_l : a ≤ e) (w : e ≤ A.n) :
    Insert (A.take e) (B.take (e+d)) a d := by
  have s := t.length
  refine ⟨t.base,by rw [take_n,take_n];omega,?_,?_⟩
  · rw [take_n,min_eq_left w]
    apply (((t.move.restrict w).source (take_same _ _))).target (take_same _ _).symm
    intro j r;unfold push;split <;> omega
  intro h i j k u v b;exact t.gap k u v (take_bit.mp b).2

theorem Insert.carry (t : Insert A B a d) (l : a ≤ j) (w : j < A.n)
    (s : h.size ≤ a) (b : A h i j) : B h (push a d i) (j+d) := by
  have q := t.move.carry w b
  rw [push_right l,map_left (valid b) s] at q;exact q

theorem Insert.back (t : Insert A B a d) (l : a ≤ j) (w : j < A.n)
    (b : B h i (j+d)) : ∃ k g, A g k j ∧ i = push a d k ∧ h ≤ g.map (push a d) := by
  rcases lt_or_ge i a with r|r
  · have f := (t.move.late w l r).mp b
    have z := Table.size f
    exact ⟨i,h,f,(push_left r).symm,(map_left (valid f) (z.trans r)).symm.le⟩
  have q : a+d ≤ i := le_of_not_gt fun u => t.gap r u (by omega) b
  have f : push a d (i-d) = i := by rw [push_right (by omega)];omega
  rw [← f,← push_right l] at b
  obtain ⟨_,g,c,e⟩ := t.move.back w (by have := lt b;rw [f,push_right l] at this;omega : i-d < j)
    (.last t.move.strict _) b
  exact ⟨_,g,c,f.symm,e⟩

theorem Insert.endPoint (t : Insert A B a d) (l : a ≤ e) (p : EndPoint A e r) :
    EndPoint B (e+d) (push a d r) := by
  have z := t.base
  have w := p.mark.bound
  have prev {h i} (b : B h i (e+d)) : h ≤ bare 2 0 ∧
      (h = bare 2 0 → i ≤ 2) ∧ (2 ≤ i → h < bare 2 0 → h = G ∧ i ≤ push a d r) := by
    obtain ⟨j,g,f,rfl,q⟩ := t.back l w b
    rcases lt_or_ge j 2 with m|m
    · rw [push_left (by omega : j < a)]
      rw [map_left (valid f) ((Table.size f).trans (by omega))] at q
      exact ⟨q.trans (p.mark.high f).1,fun _ => m.le,fun v => (m.not_ge v).elim⟩
    rcases (p.mark.high f).1.eq_or_lt with rfl|n
    · have u := (p.mark.high f).2 rfl
      obtain rfl : j=2 := u.antisymm m
      rw [map_left (valid f) (by change 3 ≤ a;omega)] at q
      rw [push_left z] at b ⊢
      refine ⟨q,fun _ => le_rfl,fun _ v => ⟨?_,?_⟩⟩
      · have c := (t.move.late w l z).mp b
        exact (p.bound le_rfl ((p.mark.right_iff le_rfl).mpr ⟨c,v⟩)).1
      exact p.lower.trans (by unfold push;split <;> omega)
    obtain ⟨rfl,s⟩ := p.bound m ((p.mark.right_iff m).mpr ⟨f,n⟩)
    rw [map_left (valid f) (by change 1 ≤ a;omega)] at q
    refine ⟨q.trans n.le,fun eq => ((q.trans_lt n).ne eq).elim,fun _ _ =>
      ⟨q.antisymm (minG b),?_⟩⟩
    unfold push;split_ifs <;> omega
  have c : B.Peak (e+d) (bare 2 0) 2 := by
    have u := t.carry l w (by change 3 ≤ a;omega) p.mark.bit
    rw [push_left z] at u
    exact ⟨u,fun b => ⟨(prev b).1,(prev b).2.1⟩⟩
  have q : 2 ≤ push a d r := p.lower.trans (by unfold push;split <;> omega)
  refine ⟨c,q,(c.right_iff q).mpr ⟨t.carry l w (by change 1 ≤ a;omega)
    ((p.mark.right_iff p.lower).mp p.site).1,((p.mark.right_iff p.lower).mp p.site).2⟩,?_⟩
  intro h i u b
  obtain ⟨f,l⟩ := (c.right_iff u).mp b
  exact (prev f).2.2 u l

theorem Insert.after (t : Insert A B a d) (l : a ≤ e) (p : After A e r) :
    After B (e+d) (push a d r) := by
  have z := t.base
  have y := t.length
  have h := p.root
  have s := p.early
  have u := t.move
  refine ⟨by unfold push;split <;> omega,by unfold push;split <;> omega,?_,?_⟩
  · intro j m n
    have k := t.carry (show a ≤ j-d by omega) (show j-d < A.n by omega)
      (by change 1 ≤ a;omega) (p.site (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at k;exact k
  intro g i j m n b
  have k := bound b
  obtain ⟨q,h,f,rfl,c⟩ := t.back (show a ≤ j-d by omega) (show j-d < A.n by omega)
    (show B g i (j-d+d) by rw [Nat.sub_add_cancel (by omega)];exact b)
  obtain ⟨rfl,e⟩ := p.limit (by unfold push at m;split at m <;> omega) (by omega) f
  rw [map_left (valid f) (by change 1 ≤ a;omega)] at c
  exact ⟨c.antisymm (minG b),by unfold push;split_ifs <;> omega⟩

end
end R5Series.Layer
