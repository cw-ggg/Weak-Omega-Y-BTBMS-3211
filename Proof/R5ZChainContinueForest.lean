import R5ZChainContinueFormula

/-! 第五列以内的所有原生后裔都由完整臂或单个根接在已有前缀后组成。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5ZChain (hi)
open Ordinal
variable {T V : Table} {a n p d x j : ℕ} {h : Addr}

inductive Forest : Table → Prop
  | nil {T : Table} (w : T.n = 5) : Forest T
  | mark {T : Table} {p : ℕ} (w : T.n = p+1) (q : T.Peak p (hi 0) 4) (f : Forest (T.take p)) : Forest T
  | full {T : Table} {p : ℕ} (o : Arm T p) (f : Forest (T.take p)) : Forest T

theorem Forest.tip (o : Arm T p) (f : Forest (T.take p)) (n : ℕ) : Forest (term o.tip n) := by
  induction n with
  | zero =>
    rw [term_zero]
    exact .mark (by rw [take_n];have := o.length;omega)
      (o.root.transport ((take_same T _).symm (Nat.lt_succ_self p))) (by rw [take_take _ (Nat.le_succ _)];exact f)
  | succ n ih =>
    exact .mark (by rw [term_n,border,border,Nat.succ_mul];omega)
      (R5ZChainArms.renew o.tip o.root.left o.root n) (by rw [term_head];exact ih)

theorem Forest.copy (o : Arm T p) (f : Forest (T.take p)) (w : T.n = a+1)
    (q : T.Peak a (hi 0) p) (l : p+2 ≤ a) (n : ℕ) : Forest (term q n) := by
  induction n with
  | zero =>
    exact .full (o.copy w q l 0).1 (by rw [anchor,zero_mul,add_zero,term_cut _ _ q.left.le];exact f)
  | succ n ih =>
    exact .full (o.copy w q l _).1 (by rw [anchor,← border_succ q.left,term_head];exact ih)

theorem Forest.split (f : Forest T) (l : 5 < T.n) :
    (∃ p, T.n = p+1 ∧ T.Peak p (hi 0) 4 ∧ Forest (T.take p)) ∨
    (∃ x h a, ∃ q : T.Peak x h a, T.n = x+1 ∧ 5 ≤ a ∧ ∀ n, Forest (term q n)) := by
  cases f with
  | nil w => omega
  | mark w q b => exact .inl ⟨_,w,q,b⟩
  | @full _ p o b =>
    right;rcases o.length.eq_or_lt with e|e
    · exact ⟨_,_,_,o.tip,e.symm,o.begin,tip o b⟩
    rcases o.split e with ⟨x,w,q,z,_⟩|⟨x,h,a,w,q,z⟩
    · exact ⟨_,_,_,q,w,o.begin,copy o b w q z⟩
    have y := o.begin
    exact ⟨_,_,_,q,w,by omega,fun n => .full (o.inner (term_step q w z n))
      (by rw [term_cut _ _ (by have := q.left;omega : p ≤ x)];exact b)⟩

theorem Forest.step (f : Forest T) (e : Edge 5 V T) : Forest V := by
  have l : 5 < T.n := by cases e with
    | take => omega
    | copy _ q => have := q.left;omega
  rcases f.split l with ⟨x,w,q,b⟩|⟨x,h,a,q,w,z,r⟩
  · cases e with
    | take y _ => rw [Nat.succ.inj (y.symm.trans w)];exact b
    | copy y u _ _ _ =>
      obtain rfl := Nat.succ.inj (y.symm.trans w)
      obtain ⟨_,rfl⟩ := q.unique u;omega
  cases e with
  | take y _ => rw [Nat.succ.inj (y.symm.trans w),← term_zero q];exact r _
  | copy y u _ t k =>
    obtain rfl := Nat.succ.inj (y.symm.trans w)
    obtain ⟨rfl,rfl⟩ := q.unique u
    rw [term_eq u t k];exact r _
end R5ZChainContinue
