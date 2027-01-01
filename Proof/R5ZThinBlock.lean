import R5ZThinDigits

/-! 单块在 1 上都有正要求。首个 3 恰是只在 0、1 取最低行的位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num num_take)
open Letter (Relative)
variable {s t u : Expr} {i e b x : ℕ} {A : Table}

def Shape (s : Expr) := s.val = [1] ∨ Letter.Thin s

def Head (s : Expr) := s.val = [1,2] ∨ Letter.Strong s

structure Block (s : Expr) : Prop extends Letter.Thin s where
  single : 2 ∉ s.val.drop 2

theorem Shape.start (h : Shape s) : ∃ w, s.val = 1 :: w := by
  rcases h with h|h
  · exact ⟨_,h⟩
  obtain ⟨_,f⟩ := h.start;exact ⟨_,f⟩

theorem Shape.tail (h : Shape s) : 1 ∉ s.val.tail := by
  rcases h with h|h
  · simp [h]
  exact h.tail

theorem Shape.wide (h : Shape s) : 0 < len s := by
  obtain ⟨l,e⟩ := h.start;unfold len;rw [e];simp

theorem Shape.low (h : Shape s) : Attached (code s) 0 1 := by
  rcases h with h|h
  · intro g i j _ _ k l
    rw [code_n,len,h] at l;simp at l;omega
  exact h.attached

theorem Shape.min (h : Shape s) {i : ℕ} (hi : i ∈ s.val.tail) : 2 ≤ i := by
  obtain ⟨a,e⟩ := h.start
  have v := s.property
  rw [e] at v
  obtain ⟨_,f,k⟩ := v.resolve_left (by simp)
  rw [e,List.tail_cons,(List.cons.inj f).2] at hi
  have := k i hi
  have m := h.tail
  rw [e,List.tail_cons,(List.cons.inj f).2] at m
  have y : i ≠ 1 := by intro y;subst i;contradiction
  omega

theorem Block.link (u : Block s) : Linked (code s) 1 (code s).n := by
  intro i b w
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have z := u.toThin.link (by omega : 0 < i) w
    obtain ⟨g,j,p⟩ := (split_last (code s) i).resolve_left (fun f => f z)
    rcases Nat.eq_zero_or_pos j with rfl|l
    · obtain rfl := (u.cross (by decide : 0 < 1) b.le p.bit).1
      rw [code_n] at w
      let t := Dynamics.take s (i+1)
      have f : len t = i+1 := List.length_take.trans (min_eq_left w)
      have q : (code t).Peak i G 0 := by
        unfold t;rw [code_take]
        exact ⟨take_bit.mpr ⟨by omega,p.bit⟩,fun v => p.high (take_bit.mp v).2⟩
      have r := Letter.peak_value f q
      change s.val.take (i+1) = (s.val.take (i+1)).take i ++ [2] at r
      rw [List.take_take,min_eq_left (Nat.le_succ i),List.take_succ_eq_append_getElem w] at r
      have y := (List.cons.inj (List.append_cancel_left r)).1
      have k : i-2 < (s.val.drop 2).length := by rw [List.length_drop];unfold len at w;omega
      have h := List.getElem_mem k
      simp only [List.getElem_drop,Nat.add_sub_of_le b,y] at h
      exact (u.single h).elim
    rcases (show 1 ≤ j from l).eq_or_lt with rfl|r
    · exact lower p.bit (Loc.of_bit (u.toThin.link Nat.one_pos (by omega))) (minG p.bit)
    exact Table.trans (ih _ p.left r (p.left.trans w)) p.bit (minG p.bit)

theorem active_num (u : Letter.Thin s) (y : (code s) G 1 i) : 3 ≤ num s.val i := by
  have w := bound y
  rw [code_n] at w
  let t := Dynamics.take s (i+1)
  have f : len t = i+1 := List.length_take.trans (min_eq_left w)
  obtain ⟨n,m⟩ := Letter.active_last f (by unfold t;rw [code_take];exact take_bit.mpr ⟨by omega,y⟩)
    (by unfold t;rw [code_take];exact u.cross.take _)
  have r : num (s.val.take (i+1)) i = n+3 := last_num f m
  rw [num_take _ (by omega)] at r;omega

theorem high_num (u : Block s) (y : Letter.High (code s) i) : 4 ≤ num s.val i := by
  obtain ⟨g,j,z,l,h⟩ := y
  have w := bound z
  have link := u.link (l.trans_lt (lt z)) w
  obtain ⟨k,a,p⟩ := (split_last (code s) i).resolve_left (fun f => f z)
  have r := u.cross.active p l z
  have m : p.down G 1 i := by
    rcases r.eq_or_lt with rfl|r
    · apply p.edge_iff.mpr
      refine ⟨loc link,?_⟩
      rcases h with h|h
      · exact (minG z).trans_lt (p.above z h)
      exact h.trans_le (p.high z).1
    exact (p.left_iff r).mpr (u.link r (p.left.trans w))
  rw [code_n] at w
  let t := Dynamics.take s (i+1)
  have f : len t = i+1 := List.length_take.trans (min_eq_left w)
  have q : (code t).Peak i k a := by
    unfold t;rw [code_take]
    exact ⟨take_bit.mpr ⟨by omega,p.bit⟩,fun v => p.high (take_bit.mp v).2⟩
  have m' : q.down G 1 i := by
    rcases r.eq_or_lt with rfl|d
    · obtain ⟨_,b⟩ := p.edge_iff.mp m
      exact q.edge_iff.mpr ⟨by unfold t;rw [code_take];exact loc (take_bit.mpr ⟨by omega,link⟩),b⟩
    rw [q.left_iff d];unfold t;rw [code_take];exact take_bit.mpr ⟨Nat.lt_succ_of_lt p.left,(p.left_iff d).mp m⟩
  obtain ⟨v,w',eq,_,h⟩ := Figure.Affine.reduce f q
  have c : Cross (code v) 1 1 := by
    rw [eq];apply Cross.down _ q r;unfold t;rw [code_take];exact u.cross.take _
  rw [← eq] at m'
  obtain ⟨n,a'⟩ := Letter.active_last w' m' c
  have d := last_num w' a'
  change num (s.val.take (i+1)) i = _ at h
  rw [num_take _ (by omega)] at h;omega

theorem footing (q : b < e) (w : e ≤ A.n) (o : A.Ordered)
    (p : ∀ ⦃i j⦄, i ≤ b → e ≤ j → j < A.n → A G i j)
    (k : ∀ ⦃g i⦄, A G b e → A g i e → g = G ∧ i ≤ b) : Footing A e b := by
  refine ⟨q,w,?_⟩
  intro g i j l y z
  refine ⟨fun t => ?_,?_⟩
  · have f {g i} := @k g i (p le_rfl le_rfl (y.trans_lt z))
    rcases y.eq_or_lt with rfl|r
    · exact f t
    apply f
    by_contra s
    obtain ⟨m,h,_,_,v,u⟩ := o r l t s
    obtain ⟨rfl,a⟩ := f v;exact u (p a y z)
  rintro ⟨rfl,m⟩;exact p m y z

theorem foot_two (u : Letter.Thin s) (l : 1 < e) (w : e ≤ len s)
    (n : e < len s → num s.val e = 2) : Footing (code s) e 0 := by
  refine footing (by omega) (by rwa [code_n]) (code_order _) ?_ ?_
  · intro i j k y z;obtain rfl := Nat.eq_zero_of_le_zero k;exact u.link (by omega) z
  intro g i _ t
  rcases Nat.eq_zero_or_pos i with rfl|r
  · exact ⟨(u.cross Nat.one_pos l.le t).1,le_rfl⟩
  have z := bound t
  obtain ⟨h,a,p⟩ := (split_last (code s) e).resolve_left (fun f => f t)
  have y := u.cross.active p r t
  rw [code_n] at z
  let v := Dynamics.take s (e+1)
  have f : len v = e+1 := List.length_take.trans (min_eq_left z)
  have q : (code v).Peak e h a := by
    unfold v;rw [code_take]
    exact ⟨take_bit.mpr ⟨by omega,p.bit⟩,fun v => p.high (take_bit.mp v).2⟩
  have b : q.down G 0 e := by
    rw [q.left_iff y];unfold v;rw [code_take]
    exact take_bit.mpr ⟨Nat.lt_succ_of_lt p.left,u.link y (p.left.trans p.bound)⟩
  obtain ⟨v',w',eq,_,h⟩ := Figure.Affine.reduce f q
  rw [← eq] at b
  obtain ⟨m,a'⟩ := Letter.positive_last w' b
  have d := last_num w' a'
  change num (s.val.take (e+1)) e = _ at h
  rw [num_take _ (by omega),n z] at h;omega

theorem foot_three (u : Block s) (l : 1 < e) (w : e ≤ len s)
    (n : e < len s → num s.val e = 3) : Footing (code s) e 1 := by
  refine footing l (by rwa [code_n]) (code_order _) ?_ ?_
  · intro i j k y z;rcases k.eq_or_lt with rfl|r
    · exact u.link (by omega) z
    obtain rfl : i = 0 := by omega
    exact u.toThin.link (by omega) z
  intro g i _ t
  rcases Nat.eq_zero_or_pos i with rfl|r
  · exact ⟨(u.cross Nat.one_pos l.le t).1,Nat.zero_le _⟩
  have a : ¬ Letter.High (code s) e := by
    have z := bound t;rw [code_n] at z
    intro m;have := high_num u m;rw [n z] at this;omega
  exact ⟨le_antisymm (le_of_not_gt (fun y => a ⟨_,_,t,r,.inr y⟩)) (minG t),
    le_of_not_gt (fun y => a ⟨_,_,t,r,.inl y⟩)⟩
end R5Z.Thin
