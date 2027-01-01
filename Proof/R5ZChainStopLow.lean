import R5ZChainBill

/-! 固定整表阈值后，降峰和重返森林只需弱表上的条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open Ordinal
variable {T V : Table} {r a p n : ℕ} {g : Addr} {κ : Ordinal.{0}}

structure Low (κ : Ordinal.{0}) (T : Table) (r : ℕ) (q : T.Peak p g a) : Prop where
  width : T.n = p+1
  left : 4 ≤ r
  root : r ≤ a
  below : g < bare r 1
  edge : T (bare r 0) r p
  body : Grove r (T.take p)
  paid : wt 4 (T.take p) ≤ κ

variable {q : T.Peak p g a}

theorem Low.control (b : Low κ T r q) (o : Sources T) (u : r < a) : T.Peak a (bare r 1) r := by
  have l := b.left
  have k := (q.high b.edge).1
  have e := (Table.branch q.bit u k).mp b.edge
  rcases lift_visible q.left (b.body.visible (by omega) u (take_bit.mpr ⟨q.left,e⟩)) with v|⟨_,d,f⟩
  · exact v
  have h := o.sink l d f q.bit
  exact ((Addr.tip_left .sky (by omega : 0 < r) 0 0).not_ge (k.trans_eq h)).elim

theorem renew_body (q : T.Peak p g a) (l : 4 ≤ r) (b : Grove r (T.take p)) (u : r < a)
    (v : T.Peak a (bare r 1) r) (m : g ≤ bare r 1) (n : ℕ) : Grove r (term q n) := by
  have e := q.left
  have w := q.bound
  obtain ⟨_,_,mh⟩ := suffix b (by omega) u (by rw [take_n];omega)
    (fun _ => v.transport ((take_same _ _).symm e))
  induction n with
  | zero => rw [term_zero];exact b
  | succ n ih =>
    have k : a+(n+1)*(p-a) = border p a n := next_root e n
    exact (mh (slide q (n+1)) (by rw [term_n,take_n,border];omega)
      (fun _ => renewed q u v m (n+1)) (by rw [k,term_head];exact ih)).1

theorem Low.late (b : Low κ T r q) (o : Sources T) (u : r < a) (n : ℕ) :
    Grove r (term q n) := renew_body q b.left b.body u (b.control o u) b.below.le n

theorem Low.early (b : Low κ T r q) (v : r = a) : g = bare r 0 := by
  subst a
  rcases interval (valid q.bit) (q.high b.edge).1 b.below with e|⟨t,l,e⟩
  · exact e
  subst g
  exact (l.not_ge q.root_le).elim

theorem shifted_body (q : T.Peak p g a) (l : 4 ≤ a) (b : Grove a (T.take p)) (n : ℕ) :
    Grove (rootAt a p n) (term q n) ∧ wt (rootAt a p n+1) (term q n) = wt (a+1) (T.take p) :=
  b.shift (by omega) (slide q n) (by rw [term_n,take_n,border];have := q.bound;omega)

theorem first (q : T.Peak p g a) (w : T.n = p+1) (l : 4 ≤ a) (v : wt 4 (T.take p) ≤ κ)
    (h : κ < wt 4 T) : ∃ n, wt 4 (term q n) ≤ κ ∧ κ < wt 4 (term q (n+1)) := by
  classical
  rw [wt_limit q w l,Ordinal.lt_iSup_iff] at h
  have z := Nat.find_spec h
  have t : Nat.find h ≠ 0 := by intro e;rw [e,term_zero] at z;exact z.not_ge v
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero t
  exact ⟨n,le_of_not_gt (Nat.find_min h (by omega : n < Nat.find h)),by rw [e] at z;exact z⟩
end R5ZChainStop
