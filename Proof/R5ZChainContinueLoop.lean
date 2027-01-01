import R5ZChainContinueArm

/-! 末宿主位于非空串时，每份数的动作均保留最右枝并严格降低其截点秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5ZChain (hi)
open OneY.Normalization (push)
open Ordinal
variable {T V : Table} {a m k n p d x j r : ℕ} {s : List ℕ}

theorem renew_at (q : V.Peak x (bare r 1) a) (u : r < a) (root : V.Peak a (bare r 1) r)
    (n : ℕ) : (term q (n+1)).Peak (border x a n) (bare r 1) r := by
  let t := R5Series.tiles q (n+1)
  have sn := t.block n (Nat.le_succ _)
  have w : border x a n < border x a (n+1) := border_strict q.left (Nat.lt_succ_self n)
  have old {g i} (l : i < a) : term q (n+1) g i (border x a n) ↔ V g i a := by
    rw [term,take_bit,and_iff_right w,sn.late (Nat.lt_succ_self x) q.left.le l,q.left_iff l]
  refine ⟨(old u).mpr root.bit,?_⟩
  intro g i p
  rcases lt_or_ge i a with l|l
  · exact root.high ((old l).mp p)
  have z := (take_bit.mp p).2
  rw [border,← push_right q.left.le] at z
  obtain ⟨k,b,o⟩ := Span.push_range q.left (Table.lt z)
  have c : a ≤ k := by
    by_contra! f
    exact (l.trans o.cap).not_gt ((push_left f).trans_lt f)
  obtain ⟨_,d,e,y⟩ := sn.back (Nat.lt_succ_self x) b o z
  have f := shiftMono a (n*(x-a)) ((q.right_iff c).mp e).2
  rw [map_left (valid q.bit) (show (bare r 1).size ≤ a from u)] at f
  exact ⟨y.trans f.le,fun eq => ((y.trans_lt f).ne eq).elim⟩

abbrev anchor (p a n : ℕ) := p+n*(a-p)

theorem Arm.copy (o : Arm T p r) (w : T.n = a+1) (q : T.Peak a (bare r 1) p) (l : p+2 ≤ a) (n : ℕ) :
    Arm (term q n) (anchor p a n) r ∧
    wt (anchor p a n+2) (term q n) = wt (p+2) (T.take a) := by
  let D := n*(a-p)
  have u := o.begin
  have f : (T.take a).n = a := by rw [take_n,w];omega
  have v : (T.take a).Slide (term q n) p D (T.take a).n := by
    rw [f]
    apply (((((tiles q n).block n le_rfl).restrict (Nat.le_succ _)).source
      ((take_same T a).trans q.down_same.symm))).target (take_same _ _).symm
    intro j h;unfold push border;split <;> omega
  have e : (term q n).n = (T.take a).n+D := by rw [f,term_n,border]
  obtain ⟨s,r,b⟩ := (o.inner (.take w l)).stack
  obtain ⟨r',b',c⟩ := stack_move v (by omega) (by omega) e r b
  have k : anchor p a n + 2 = p+2+D := by unfold anchor D;omega
  constructor
  · refine ⟨u.trans (Nat.le_add_right _ _),?_,?_,by rw [k,e,f];omega,?_,?_⟩
    · cases n with
      | zero => rw [anchor,zero_mul,add_zero];exact o.root.transport (term_pre q _ q.left).symm
      | succ n =>
        rw [anchor,← border_succ q.left];exact renew_at q (by omega) o.root _
    · rw [show anchor p a n+1 = p+1+D by unfold anchor D;omega]
      exact peak_move v u (by omega) (o.tip.transport ((take_same T a).symm (by omega : p+1 < a)))
    · rw [k];intro h
      have m : p+2 < a := by omega
      exact peak_move v u (by omega) ((o.first (by omega)).transport ((take_same T a).symm m))
    rw [k];exact ⟨_,r',b'⟩
  rw [k,r'.value b',exact_cost b',c,r.value b,exact_cost b]

theorem Arm.split (o : Arm T p r) (l : p+2 < T.n) :
    (∃ a, T.n = a+1 ∧ T.Peak a (bare r 1) p ∧ p+2 ≤ a ∧ wt (p+2) T = Order.succ (wt (p+2) (T.take a))) ∨
    (∃ a h i, T.n = a+1 ∧ T.Peak a h i ∧ p+2 ≤ i) := by
  obtain ⟨s,r,b⟩ := o.stack
  cases r with
  | empty y => omega
  | @add T t s m e _ =>
    cases b;rename_i _ w c _
    obtain ⟨a,y⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.n ≠ 0)
    rcases (show t ≤ a by omega).eq_or_lt with rfl|u
    · refine .inl ⟨t,y,?_,m,wt_blank y m ?_⟩
      · refine ⟨?_,?_⟩
        · change col T t _ _;rw [e];exact (o.first l).bit
        intro g i d;change col T t g i at d;rw [e] at d;exact (o.first l).high d
      intro g i f z;change col T t g i at z;rw [e] at z;exact f.not_gt (Table.lt z)
    obtain ⟨h,i,q⟩ := c.control y u
    refine .inr ⟨a,h,i,y,q,?_⟩
    rcases c.classify y u q with g|⟨_,g,_⟩ <;> omega
end R5ZChainContinue
