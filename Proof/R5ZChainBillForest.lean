import R5ZChainContinue

/-! 在移动标记 r 之后继续分解任意完整臂或单根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
variable {T V : Table} {a n p d x r : ℕ} {h : Addr}

inductive Grove (r : ℕ) : Table → Prop
  | nil {T : Table} (w : T.n = r+1) : Grove r T
  | mark {T : Table} {p : ℕ} (w : T.n = p+1) (q : T.Peak p (bare r 1) r)
      (f : Grove r (T.take p)) : Grove r T
  | full {T : Table} {p : ℕ} (o : Arm T p r) (f : Grove r (T.take p)) : Grove r T

theorem of_forest (f : Forest T) : Grove 4 T := by
  induction f with
  | nil w => exact .nil w
  | mark w q _ ih => exact .mark w q ih
  | full o _ ih => exact .full o ih

theorem Grove.width (f : Grove r T) : r+1 ≤ T.n := by
  cases f with
  | nil w => exact w.ge
  | mark w q => have := q.left;omega
  | full o => exact o.begin.trans ((by omega : _ ≤ _+2).trans o.length)

theorem Grove.tip (o : Arm T p r) (f : Grove r (T.take p)) (n : ℕ) : Grove r (term o.tip n) := by
  induction n with
  | zero =>
    rw [term_zero]
    exact .mark (by rw [take_n];have := o.length;omega)
      (o.root.transport ((take_same T _).symm (Nat.lt_succ_self p))) (by rw [take_take _ (Nat.le_succ _)];exact f)
  | succ n ih =>
    exact .mark (by rw [term_n,border,border,Nat.succ_mul];omega)
      (renew_at o.tip o.root.left o.root n) (by rw [term_head];exact ih)

theorem Grove.arm (o : Arm T p r) (f : Grove r (T.take p)) (w : T.n = a+1)
    (q : T.Peak a (bare r 1) p) (l : p+2 ≤ a) (n : ℕ) : Grove r (term q n) := by
  induction n with
  | zero => exact .full (o.copy w q l 0).1 (by rw [anchor,zero_mul,add_zero,term_cut _ _ q.left.le];exact f)
  | succ n ih => exact .full (o.copy w q l _).1 (by rw [anchor,← border_succ q.left,term_head];exact ih)

theorem Grove.split (f : Grove r T) (l : r+1 < T.n) :
    (∃ p, T.n = p+1 ∧ T.Peak p (bare r 1) r ∧ Grove r (T.take p)) ∨
    (∃ x h a, ∃ q : T.Peak x h a, T.n = x+1 ∧ r+1 ≤ a ∧ ∀ n, Grove r (term q n)) := by
  cases f with
  | nil w => omega
  | mark w q b => exact .inl ⟨_,w,q,b⟩
  | @full _ p o b =>
    right;rcases o.length.eq_or_lt with e|e
    · exact ⟨_,_,_,o.tip,e.symm,o.begin,tip o b⟩
    rcases o.split e with ⟨x,w,q,z,_⟩|⟨x,h,a,w,q,z⟩
    · exact ⟨_,_,_,q,w,o.begin,arm o b w q z⟩
    have y := o.begin
    exact ⟨_,_,_,q,w,by omega,fun n => .full (o.inner (term_step q w z n))
      (by rw [term_cut _ _ (by have := q.left;omega : p ≤ x)];exact b)⟩
end R5ZChainBill
