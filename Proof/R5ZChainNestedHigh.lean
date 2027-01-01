import R5ZChainNestedGap

/-! 反映高地址和实际供体。纯底行切不能把新的祖先带进末端。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}
variable {q : A.Peak x h a} {m : ℕ}

theorem high_back (o : Sources A) (d : 4 ≤ a) (s : q.down.Tiles B a x n)
    (e : k ≤ n) (l : 4 ≤ r) (c : j < x) (p : B (H r) t (mv x a k j)) :
    ∃ r' t', r = mv x a k r' ∧ t = mv x a k t' ∧ A (H r') t' j := by
  have back {i} (b : B (H r) i (mv x a k j)) : ∃ i', i = mv x a k i' := by
    rcases left_or_image x a k i with ⟨u,v⟩|v
    · have f : a ≤ j := le_of_not_gt fun z => u.not_gt ((Table.lt b).trans_eq (push_left z) |>.trans z)
      exact (no_cross_high o d s e l u v f c.le b).elim
    exact v
  obtain ⟨r',rfl⟩ := back (Table.root p)
  obtain ⟨t',rfl⟩ := back p
  exact ⟨_,_,rfl,rfl,(q.down_same c).mp ((s.block _ e).reflect (Nat.lt_succ_of_lt c) p)⟩

theorem col_form (q : A.Peak x h a) (v : j < border x a n) :
    ∃ k i, k ≤ n ∧ i < x ∧ j = mv x a k i := by
  rcases lt_or_ge j a with l|l
  · exact ⟨0,j,Nat.zero_le _,l.trans q.left,(push_left l).symm⟩
  obtain ⟨i,k,y,b,f,w⟩ := slots_range q.left l v
  exact ⟨k,i,f,b,w.trans (push_right y).symm⟩

theorem no_gap_G (e : h = G) (s : q.down.Tiles B a x n) (y : k ≤ n)
    (v : a ≤ i) (b : i < mv x a k a) (p : B g i (mv x a k a)) : False := by
  obtain ⟨m,t,z,w,c,rfl⟩ := locate q.left v b
  have u := at_seam s y z v (pushMono a (m*(x-a)) c) le_rfl q.left.le p
  obtain ⟨_,r,f,_⟩ := (s.block _ (z.le.trans y)).back (Nat.lt_succ_self x) c
    (.last (pushMono a _) t) u
  obtain ⟨l,b'⟩ := (q.right_iff w).mp f
  exact b'.not_ge (e.trans_le (minG l))

theorem leaf_copy (o : Sources A) (pre : Good (A.take x)) (d : 4 ≤ a) (q : A.Peak x h a)
    (l : 4 ≤ r) (b : r < t) (p : term q n (H r) t j) (z : term q n g i j) : i ≤ t := by
  obtain ⟨k,j,e,c,rfl⟩ := col_form q (take_bit.mp p).1
  have s := tiles q n
  obtain ⟨r',t',rfl,rfl,y⟩ := high_back o d s e l c (take_bit.mp p).2
  have r := unmoved d l
  have f := (pushMono a (k*(x-a))).lt_iff_lt.mp b
  have w := (take_bit.mp z).2
  have m := s.block _ e
  rcases lt_or_ge i a with v|v
  · exact (pre.leaf r f (take_bit.mpr ⟨c,y⟩) (take_bit.mpr ⟨c,(q.down_same c).mp ((m.early (Nat.lt_succ_of_lt c) v).mp w)⟩)).trans (m.strict.id_le _)
  have u : a ≤ j := le_of_not_gt fun t => v.not_gt (((Table.lt w).trans_eq (push_left t)).trans t)
  rcases u.eq_or_lt with rfl|u
  · exact (no_gap_G (o.sink r f y q.bit) s e v (Table.lt w) w).elim
  obtain ⟨i',u',v'⟩ := Span.push_range u (Table.lt w)
  obtain ⟨_,_,p',_⟩ := m.back (Nat.lt_succ_of_lt c) u' v' w
  exact v'.cap.trans (m.strict.monotone (pre.leaf r f (take_bit.mpr ⟨c,y⟩) (take_bit.mpr ⟨c,(q.down_same c).mp p'⟩)))

theorem record_cover (b : A g i j) : ∃ u t, RecordEdge A u i t ∧ g ≤ u := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have f : {v | A v i j}.Finite := (A.finite j).subset (fun _ e => ⟨i,e⟩)
    obtain ⟨v,c,z⟩ := Set.Finite.exists_maximalFor id _ f ⟨g,b⟩
    have hi : ∀ ⦃w⦄, A w i j → w ≤ v := fun ⦃w⦄ e => le_of_not_gt (fun p => p.not_ge (z e p.le))
    by_cases l : ∀ ⦃w k⦄, A w k j → v ≤ w → k ≤ i
    · exact ⟨_,_,⟨⟨c,l⟩,hi⟩,hi b⟩
    push Not at l
    obtain ⟨w,k,d,r,y⟩ := l
    exact ih k (Table.lt d) ((Table.branch d y ((hi b).trans r)).mp b)

theorem source_back (q : A.Peak x h a) (b : term q n g i j) :
    ∃ k t u v, k ≤ n ∧ t < x ∧ i = mv x a k t ∧ A u t v ∧ g ≤ u.map (mv x a k) := by
  obtain ⟨_,_,w,m⟩ := record_cover b
  cases origins q w with
  | old l y p => exact ⟨_,_,_,_,l,(Table.lt p.bit).trans y,rfl,p.bit,m⟩
  | lower l _ p _ => exact ⟨_,_,_,_,l.le,Table.lt p.bit,rfl,p.bit,m⟩
  | root l _ f => exact ⟨_,_,_,_,l.le,q.left,rfl,q.bit,m.trans (Addr.strict (pushMono _ _) f).le⟩
end R5ZChainNested
