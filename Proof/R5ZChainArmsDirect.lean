import R5ZChainArmsTransfer

/-! 不经由更靠右的同价或更高价祖先的直接要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OneY.Normalization (push push_strict)
variable {T U : Table} {h g u : Addr} {a x n i j t d k r : ℕ}

structure Direct (T : Table) (h : Addr) (i j : ℕ) : Prop where
  bit : T h i j
  last : ∀ ⦃u k⦄, T u k j → h ≤ u → k ≤ i

theorem direct_peak (q : T.Peak x h a) : Direct T h a x :=
  ⟨q.bit,fun ⦃_ _⦄ b l => (q.high b).2 ((q.high b).1.antisymm l)⟩

theorem Direct.same (b : Direct U g i j) (v : T.Same U n) (l : j < n) : Direct T g i j :=
  ⟨(v l).mpr b.bit,fun ⦃_ _⦄ y f => b.last ((v l).mp y) f⟩

/-- 被挤在一个组内的非末列不能成为直接控制根。 -/
theorem Direct.reflect (b : Direct U g t (push a d j)) (s : Slide T U a d n) (v : j < n)
    (l : a < j) : ∃ i h, t = push a d i ∧ Direct T h i j ∧ g ≤ h.map (push a d) := by
  obtain ⟨i,k,o⟩ := Span.push_range l (Table.lt b.bit)
  obtain ⟨_,h,y,z⟩ := s.back v k o b.bit
  have w := o.cap.antisymm (b.last (s.carry v y) z)
  refine ⟨i,h,w,⟨y,?_⟩,z⟩
  intro u r p f
  have e := b.last (s.carry v p) (z.trans ((shiftMono a d).monotone f))
  exact le_of_not_gt fun t' => (push_strict a d t').not_ge (e.trans_eq w)

theorem down_left (q : T.Peak x h a) (b : Direct q.down u i x) (l : i < a) :
    Direct T u i a := by
  refine ⟨(q.left_iff l).mp b.bit,?_⟩
  intro _ _ p f;exact b.last ((q.left_iff (Table.lt p)).mpr p) f

theorem down_right (q : T.Peak x h a) (b : Direct q.down u i x) (l : a ≤ i) :
    Direct T u i x ∧ u < h := by
  obtain ⟨e,d⟩ := (q.right_iff l).mp b.bit
  refine ⟨⟨e,?_⟩,d⟩
  intro g k p f
  rcases le_or_gt k i with y|y
  · exact y
  have r : g < h := (q.high p).1.lt_of_ne (fun z => (y.trans_le' l).not_ge ((q.high p).2 z))
  exact b.last ((q.right_iff (l.trans y.le)).mpr ⟨p,r⟩) f

abbrev mv (x a k : ℕ) := push a (k*(x-a))

theorem body (q : T.Peak x h a) (k' : k ≤ n) (l : a < r) (v : r ≤ x)
    (b : Direct (term q n) g t (mv x a k r)) :
    ∃ i u, t = mv x a k i ∧ Direct q.down u i r ∧ g ≤ u.map (mv x a k) := by
  have lt := (take_bit.mp b.bit).1
  have p := b.same (take_same _ _).symm lt
  exact p.reflect ((R5Series.tiles q n).block k k') (Nat.lt_succ_of_le v) l
end R5ZChainArms
