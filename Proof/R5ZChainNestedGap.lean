import R5ZChainNestedBase

/-! 沿旧父所在块回溯到首个接缝。固定标记及随列移动的标记均无高边穿过该缝。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}
variable {q : A.Peak x h a} {m : ℕ}

theorem left_or_image (x a k t : ℕ) : (a ≤ t ∧ t < mv x a k a) ∨ ∃ i, t = mv x a k i := by
  rcases lt_or_ge t a with y|y
  · exact .inr ⟨t,(push_left y).symm⟩
  rcases lt_or_ge t (mv x a k a) with l|l
  · exact .inl ⟨y,l⟩
  rw [mv,push_at] at l
  exact .inr ⟨t-k*(x-a),by rw [mv,push_right (by omega)];omega⟩

theorem earlier (e : a < x) (v : m < k) : mv x a m x ≤ mv x a k a := by
  rw [← new_root e,mv,mv,push_at,push_at];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ v) _

theorem locate (e : a < x) (l : a ≤ t) (v : t < mv x a k a) :
    ∃ m i, m < k ∧ a ≤ i ∧ i < x ∧ t = mv x a m i := by
  obtain ⟨i,m,b,c,_,y⟩ := slots_range (n:=k) e l (by rw [border,← push_right e.le];exact v.trans (pushMono a (k*(x-a)) e))
  have z : t = mv x a m i := y.trans (push_right b).symm
  refine ⟨m,i,?_,b,c,z⟩
  by_contra! p
  rw [z,mv,mv,push_right b,push_at] at v
  have := Nat.mul_le_mul_right (x-a) p;omega

theorem inside (s : q.down.Tiles B a x n) (e : k ≤ n) (l : a ≤ t)
    (v : t < mv x a k a) (d : a ≤ j) (w : j ≤ x) (p : B g t (mv x a k j)) : B g t (mv x a k a) := by
  rcases d.eq_or_lt with rfl|d
  · exact p
  have z : OmegaY.Normalization.Scale.Group (mv x a k) a t := ⟨v.le,fun ⦃_⦄ y => (push_left y).trans_lt (y.trans_le l)⟩
  exact ((s.block k e).back (Nat.lt_succ_of_le w) d z p).1.resolve_left (fun t => v.ne t.1)

theorem at_seam (s : q.down.Tiles B a x n) (e : k ≤ n) (y : m < k) (l : a ≤ t)
    (v : t < mv x a m x) (d : a ≤ j) (w : j ≤ x) (p : B g t (mv x a k j)) : B g t (mv x a m x) := by
  have z := inside s e l (v.trans_le (earlier q.left y)) d w p
  clear p
  induction k with
  | zero => omega
  | succ k ih =>
    rw [new_root q.left] at z
    rcases (Nat.le_of_lt_succ y).eq_or_lt with rfl|f
    · exact z
    exact ih (by omega) f (inside s (by omega) l (v.trans_le (earlier q.left f)) q.left.le le_rfl z)

theorem no_cross_high (o : Sources A) (d : 4 ≤ a) (s : q.down.Tiles B a x n)
    (e : k ≤ n) (l : 4 ≤ r) (y : a ≤ t) (z : t < mv x a k a) (b : a ≤ j) (c : j ≤ x)
    (p : B (H r) t (mv x a k j)) : False := by
  have no {r t : ℕ} (f : r < a ∨ r = t) (w : a ≤ t) (u : t < mv x a k a) (v : 4 ≤ r)
      (g : B (H r) t (mv x a k j)) : False := by
    obtain ⟨m,i,mk,ai,ix,rfl⟩ := locate q.left w u
    have r' : ∃ r', r = mv x a m r' := f.elim (fun f => ⟨_,(push_left f).symm⟩) (fun f => ⟨_,f⟩)
    obtain ⟨r',rfl⟩ := r'
    have t' := at_seam s e mk w (pushMono a (m*(x-a)) ix) b c g
    exact o.no_high d q (unmoved d v) ai ((s.block m (mk.le.trans e)).reflect (Nat.lt_succ_self x) t')
  rcases lt_or_ge r a with ra|ra
  · exact no (.inl ra) y z l p
  exact no (.inr rfl) ra ((show r ≤ t from Table.le p).trans_lt z) l (Table.root p)
end R5ZChainNested
