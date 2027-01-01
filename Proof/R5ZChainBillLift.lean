import R5ZChainBillRoot

/-! 低行切在臂根时，各份首根恢复到原标记，其余臂整段平移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment R5ZChainContinue
open OneY.Normalization (push)
variable {T V : Table} {r a x p t j d n : ℕ} {g : Addr}

theorem renewed (q : T.Peak x g a) (l : r < a) (o : T.Peak a (bare r 1) r)
    (h : g ≤ bare r 1) (n : ℕ) : (term q n).Peak (rootAt a x n) (bare r 1) r := by
  cases n with
  | zero =>
    rw [rootAt,zero_mul,add_zero];exact o.transport (term_pre _ _ q.left).symm
  | succ n =>
    rw [next_root q.left]
    have m := (R5Series.tiles q (n+1)).block n (Nat.le_succ _)
    have w : border x a n < border x a (n+1) := border_strict q.left (Nat.lt_succ_self n)
    have old {u i} (e : i < a) : term q (n+1) u i (border x a n) ↔ T u i a := by
      rw [term,take_bit,and_iff_right w,m.late (Nat.lt_succ_self x) q.left.le e,q.left_iff e]
    refine ⟨(old l).mpr o.bit,?_⟩
    intro u i b
    rcases lt_or_ge i a with e|e
    · exact o.high ((old e).mp b)
    have z := (take_bit.mp b).2
    rw [border,← push_right q.left.le] at z
    obtain ⟨k,b',y⟩ := Span.push_range q.left (Table.lt z)
    have c : a ≤ k := le_of_not_gt fun f => (e.trans y.cap).not_gt ((push_left f).trans_lt f)
    obtain ⟨_,_,v,u'⟩ := m.back (Nat.lt_succ_self x) b' y z
    have f := shiftMono a (n*(x-a)) (((q.right_iff c).mp v).2.trans_le h)
    rw [map_left (valid o.bit) (show (bare r 1).size ≤ a from l)] at f
    exact ⟨u'.trans f.le,fun eq => ((u'.trans_lt f).ne eq).elim⟩

theorem anchor_before (o : Arm T p r) (u : 0 < r) (b : T.Peak a (bare r 1) r) : a ≤ p := by
  by_contra! l
  have no {t} (e : r < t) (v : T (bare r 1) t a) : False := e.not_ge ((b.high v).2 rfl)
  rcases (Nat.succ_le_of_lt l).eq_or_lt with e|e
  · subst a;exact no o.begin o.tip.bit
  obtain ⟨s,v,k⟩ := o.stack
  obtain ⟨_,h,f⟩ := visible_stack v k e u o.begin (o.first (Nat.succ_le_of_lt e |>.trans_lt b.bound))
    (Table.lower b.bit (Loc.head _ 0 _) (bare_mono r (by decide : 0 < 1)).le)
  exact no h f

theorem arm_lift (o : Arm T p r) (l : r < a) (s : a ≤ p) (v : T.Slide V a d T.n)
    (w : V.n = T.n+d) (b : V.Peak (a+d) (bare r 1) r) :
    Arm V (p+d) r ∧ wt (p+d+2) V = wt (p+2) T := by
  have m := o.length
  have peak {i x} (e : a ≤ i) (p : T.Peak x (bare r 1) i) : V.Peak (x+d) (bare r 1) (i+d) := by
    have t := (v.restrict p.bound).peak (.push (e.trans_lt p.left) _) p
    rw [push_right (e.trans p.left.le),push_right e,map_left (valid p.bit) (show (bare r 1).size ≤ a from l)] at t
    exact t
  obtain ⟨_,u,y⟩ := o.stack
  obtain ⟨u',y',z⟩ := stack_move v (by omega) (by omega) w u y
  have k : p+d+2 = p+2+d := by omega
  refine ⟨⟨by omega,?_,?_,by omega,?_,by rw [k];exact ⟨_,u',y'⟩⟩,?_⟩
  · rcases s.eq_or_lt with rfl|s
    · exact b
    have t := (v.restrict o.root.bound).peak (.push s _) o.root
    rw [push_right s.le,push_left l,map_left (valid o.root.bit) (show (bare r 1).size ≤ a from l)] at t;exact t
  · rw [show p+d+1 = p+1+d by omega];exact peak s o.tip
  · intro e;rw [k];exact peak s (o.first (by omega))
  rw [k,u'.value y',exact_cost y',z,u.value y,exact_cost y]
end R5ZChainBill
