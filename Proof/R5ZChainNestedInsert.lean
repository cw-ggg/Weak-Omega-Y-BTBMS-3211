import R5ZChainNestedMark

/-! 插入内行强迫旧控制为同标记高地址。旧计价须经过一枚有见证的内行，插入内行均无见证。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}
variable {q : A.Peak x h a} {m : ℕ}

theorem gap_peak (o : Good A) (s : q.down.Tiles B a x n) (e : k ≤ n) (l : 4 ≤ r)
    (v : a ≤ t) (u : t < mv x a k a) (y : a ≤ j) (w : j ≤ x)
    (p : Row B (mv x a k r) (mv x a k j) t) : r < a ∧ h = H r := by
  have ra := (s.block k e).strict.lt_iff_lt.mp ((Table.lt (row_up p)).trans u)
  have m : mv x a k r = r := push_left ra
  have b := inside s e v u y w p
  obtain ⟨g,z,d⟩ := (s.block k e).round (Nat.lt_succ_of_lt q.left) (dest b)
  have f : Round (mv x a k) (I (mv x a k r) t) (I r a) :=
    Round.gap (pushMono _ _) (fun i p => (push_left p).trans_lt (p.trans_le v)) u
      (show (I r a).Valid from ⟨⟨trivial,Nat.zero_le _,trivial⟩,ra,by exact Nat.zero_lt_one⟩) 0
  obtain rfl := f.unique d
  have hi : Up q.down r a := z.prefix.resolve_left (by intro e;cases e)
  refine ⟨ra,o.at_top l ((q.down_same q.left).mp hi) q ?_⟩
  obtain ⟨m',i,b',ai,ix,rfl⟩ := locate q.left v u
  have b'' := at_seam s e b' v (pushMono a (m'*(x-a)) ix) y w p
  rw [m,show r = mv x a m' r from (push_left ra).symm] at b''
  have a' : q.down (I r i) i x := (s.block m' (b'.le.trans e)).reflect (Nat.lt_succ_self x) b''
  have o' := ((q.right_iff ai).mp a').2
  rcases ai.eq_or_lt with rfl|ai
  · exact o'
  exact (Addr.tip_left _ ai 0 0).trans o'

theorem gap_unmarked (o : Good A) (d : 4 ≤ a) (s : q.down.Tiles B a x n) (e : k ≤ n)
    (l : 4 ≤ r) (v : a ≤ t) (u : t < mv x a k a) (y : a ≤ j) (w : j ≤ x)
    (p : Row B (mv x a k r) (mv x a k j) t) : ¬ Mark B (mv x a k r) (mv x a k j) t := by
  obtain ⟨ra,eq⟩ := gap_peak o s e l v u y w p
  subst h
  rintro ⟨i,b,g,c⟩
  have m : mv x a k r = r := push_left ra
  rw [m] at b
  have ai := v.trans_lt (Table.lt b)
  rcases lt_or_ge i (mv x a k a) with i'|i'
  · obtain ⟨m',i0,f,af,fx,rfl⟩ := locate q.left ai.le i'
    have z := at_seam s e f ai.le (pushMono a (m'*(x-a)) fx) y w c
    obtain ⟨_,_,b',_⟩ := (s.block _ (f.le.trans e)).back (Nat.lt_succ_self x) fx (.last (pushMono a _) i0) z
    obtain rfl := af.antisymm (o.leaf l ra q.bit ((q.right_iff af).mp b').1)
    exact no_cross_high o.toSources d s (f.le.trans e) l v (Table.lt b) le_rfl q.left.le b
  rcases left_or_image x a k i with z|⟨i,rfl⟩
  · exact i'.not_gt z.2
  exact no_cross_high o.toSources d s e l v u ((s.block _ e).strict.le_iff_le.mp i')
    (((s.block _ e).strict.lt_iff_lt.mp (Table.lt c)).le.trans w) b

theorem gap_prev (o : Good A) (s : q.down.Tiles B a x n) (e : k ≤ n) (l : 4 ≤ r)
    (v : a ≤ u) (u' : u < mv x a k a) (t' : a ≤ t) (w : j ≤ x)
    (p : Row B (mv x a k r) (mv x a k j) u) (b : RecordEdge A (I r t) i j) :
    Row A r j a ∧ Mark A r j a := by
  have ti : t ≤ i := Table.le b.bit
  have aj := (t'.trans ti).trans_lt (Table.lt b.bit)
  obtain ⟨ra,eq⟩ := gap_peak o s e l v u' aj.le w p
  subst h
  have no : ¬ A (H r) a j := by
    intro z
    obtain rfl := (t'.trans ti).antisymm (o.leaf l ra z b.bit)
    exact (Addr.tip_lt ..).not_ge (b.maxAt z)
  have jx := w.lt_of_ne (by rintro rfl;exact no q.bit)
  refine ⟨?_,(interval o.ord q.bit aj jx).resolve_left no⟩
  have f : Round (mv x a k) (I (mv x a k r) u) (I r a) :=
    Round.gap (pushMono _ _) (fun i p => (push_left p).trans_lt (p.trans_le v)) u'
      (show (I r a).Valid from ⟨⟨trivial,Nat.zero_le _,trivial⟩,ra,by exact Nat.zero_lt_one⟩) 0
  exact (q.down_same jx).mp ((s.block _ e).project (Nat.lt_succ_of_lt jx) aj
    ⟨u'.le,fun ⦃_⦄ y => (push_left y).trans_lt (y.trans_le v)⟩ f p).2
end R5ZChainNested
