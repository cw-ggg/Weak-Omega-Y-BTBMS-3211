import R5ZChainArmsDirect

/-! 直接父边按位置来自旧列或已降的旧末列。首缝左段归入供体。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OneY.Normalization (push push_strict)
variable {T U : Table} {h g u : Addr} {a x n i j t d k r : ℕ}

/-- 在直接父列只保留该处最高的地址。 -/
structure RecordEdge (T : Table) (g : Addr) (i j : ℕ)  : Prop extends Direct T g i j where
  maxAt : ∀ ⦃u⦄, T u i j → u ≤ g

theorem peak_edge (q : T.Peak x h a) : RecordEdge T h a x :=
  ⟨direct_peak q,fun ⦃_⦄ e => (q.high e).1⟩

theorem RecordEdge.same (b : RecordEdge U g i j) (v : T.Same U n) (l : j < n) : RecordEdge T g i j :=
  ⟨b.toDirect.same v l,fun ⦃_⦄ y => b.maxAt ((v l).mp y)⟩

theorem RecordEdge.body (q : T.Peak x h a) (k' : k ≤ n) (l : a < r) (v : r ≤ x)
    (b : RecordEdge (term q n) g t (mv x a k r)) :
    ∃ i u, t = mv x a k i ∧ RecordEdge q.down u i r ∧ g = u.map (mv x a k) := by
  obtain ⟨i,u,rfl,m,f⟩ := R5ZChainArms.body q k' l v b.toDirect
  have c {z} (w : q.down z i r) : z.map (mv x a k) ≤ g :=
    b.maxAt (take_bit.mpr ⟨(take_bit.mp b.bit).1,((R5Series.tiles q n).block k k').carry (Nat.lt_succ_of_le v) w⟩)
  exact ⟨i,u,rfl,⟨m,fun ⦃_⦄ w => (shiftMono _ _).le_iff_le.mp ((c w).trans f)⟩,f.antisymm (c m.bit)⟩

theorem donor (q : T.Peak x h a) (b : RecordEdge q.down u i x) (l : i < a) :
    RecordEdge T u i a := ⟨down_left q b.toDirect l,fun ⦃_⦄ y => b.maxAt ((q.left_iff l).mpr y)⟩

theorem late (q : T.Peak x h a) (b : RecordEdge q.down u i x) (l : a < i) :
    RecordEdge T u i x ∧ u < h := by
  obtain ⟨e,k⟩ := down_right q b.toDirect l.le
  refine ⟨⟨e,?_⟩,k⟩
  intro g p
  exact b.maxAt ((q.right_iff l.le).mpr ⟨p,(q.high p).1.lt_of_ne (fun y => l.not_ge ((q.high p).2 y))⟩)

theorem prefix_move (u : Addr) (x a n : ℕ) (k : u.Valid) (l : u.size ≤ a) :
    u.map (mv x a n) = u := map_left k l

theorem push0 (x a : ℕ) : mv x a 0 = id := by
  funext i;unfold mv push;simp

theorem new_root (l : a < x) (k : ℕ) : mv x a (k+1) a = mv x a k x := by
  unfold mv;rw [push_at,push_right l.le,Nat.succ_mul];omega
end R5ZChainArms
