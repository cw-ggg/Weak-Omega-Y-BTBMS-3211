import R5ZChainNestedGood

/-! 搬运像的内行和末端见证可还原到旧表。位于复制间隙的见证会违反末端直接性或纯底切性质。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}
variable {q : A.Peak x h a} {m : ℕ}

theorem before_cut (q : A.Peak x h a) (w : j ≤ x) (b : q.down.BelowCol i j) : A.BelowCol i j := by
  obtain ⟨g,b⟩ := b
  rcases w.eq_or_lt with rfl|w
  · rcases lt_or_ge i a with l|l
    · exact BelowCol.trans ⟨_,(q.left_iff l).mp b⟩ ⟨_,q.bit⟩
    exact ⟨_,((q.right_iff l).mp b).1⟩
  exact ⟨_,(q.down_same w).mp b⟩

theorem mapped_row (s : q.down.Tiles B a x n) (e : k ≤ n) (w : j ≤ x)
    (c : j = x → I r t < h) (p : Row B (mv x a k r) (mv x a k j) (mv x a k t)) : Row A r j t := by
  have b := (s.block k e).reflect (h:=I r t) (Nat.lt_succ_of_le w) (i:=t) p
  rcases w.eq_or_lt with rfl|w
  · exact (q.lower_iff (c rfl)).mp b
  exact (q.down_same w).mp b

theorem root_in_gap (s : q.down.Tiles B a x n) (e : k ≤ n) (l : a ≤ u)
    (v : u < mv x a k a) (b : B g u (mv x a k a)) : B.BelowCol a (mv x a k a) := by
  cases k with
  | zero => rw [push0] at v;exact (l.not_gt v).elim
  | succ k =>
    rw [new_root q.left,mv,push_right q.left.le] at b ⊢
    exact (s.lower k (by omega)).hook q.left q.hook l ⟨_,b⟩

theorem mapped_mark (o : Good A) (size : A.n = x+1) (d : 4 ≤ a) (q : A.Peak x h a)
    (e : k ≤ n) (w : j ≤ x) (l : 4 ≤ r) (f : r < t)
    (p : Mark (term q n) (mv x a k r) (mv x a k j) (mv x a k t)) : Mark A r j t := by
  obtain ⟨u,b,g,c⟩ := p
  have s := tiles q n
  have z := (take_bit.mp c).2
  have m := s.block k e
  rcases left_or_image x a k u with ⟨au,v⟩|⟨i,rfl⟩
  · have y : a ≤ j := le_of_not_gt fun t => au.not_gt (((Table.lt c).trans_eq (push_left t)).trans t)
    have r' := inside s e au v y w z
    have t' := m.strict.lt_iff_lt.mp ((Table.lt b).trans v)
    have r0 := f.trans t'
    rw [mv,push_left r0,push_left t'] at b
    rcases au.eq_or_lt with rfl|au
    · have b' := (term_pre q n q.left).mp b
      exact (no_gap_G (o.sink l f b' q.bit) s e le_rfl v r').elim
    obtain ⟨g',c'⟩ := (root_in_gap s e au.le v r').chain ⟨_,r'⟩ au
    exact (t'.not_ge ((o.copy size q d n).leaf l f b (take_bit.mpr ⟨(take_bit.mp b).1,c'⟩))).elim
  have ij := m.strict.lt_iff_lt.mp (Table.lt z)
  have b' : q.down (H r) t i := m.reflect (Nat.lt_succ_of_lt (ij.trans_le w)) (take_bit.mp b).2
  obtain ⟨_,g',c',_⟩ := m.back (Nat.lt_succ_of_le w) ij (.last m.strict i) z
  exact ⟨i,(q.down_same (ij.trans_le w)).mp b',before_cut q w ⟨g',c'⟩⟩
end R5ZChainNested
