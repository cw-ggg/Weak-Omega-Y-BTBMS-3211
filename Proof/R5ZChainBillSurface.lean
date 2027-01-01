import R5ZChainBillFailure

/-! 弱首项为旧前缀，普通第一正项恰是旧账。超价等价于某一正支超出全部整列重复。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open TBMS.Native (Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
noncomputable section
variable {T U : Table} {p j n i r a : ℕ} {z : Cut} {c : Column} {α : Ordinal.{0}} {g : Addr}

structure Surface (i j : ℕ) (T : Table) (p : ℕ) (c : Column) (α : Ordinal.{0}) (z : Cut)
    (r : ℕ) {g : Addr} {a : ℕ} (q : T.Peak p g a) : Prop where
  book : Book i j T p c α
  word : code z = blank j c
  small : R z < cap j
  path : Reach 4 T (Blocks.B 0 (i+1))
  left : 4 ≤ r
  root : r ≤ a
  kind : g = bare r 0 ∨ ∃ u, r < u ∧ u ≤ a ∧ g = (bare r 1).tip u 0
  body : Grove r (T.take p)
  amount : wt (r+1) (T.take p) = α
  old : wt 4 (term q 0) ≤ R (child z 1)

theorem surface (l : 0 < j) (b : Book i j T p c α) (m : 4 < p) (w : code z = blank j c)
    (v : R z < cap j) (u : Reach 4 T (Blocks.B 0 (i+1))) :
    ∃ r g a, ∃ q : T.Peak p g a, Surface i j T p c α z r q := by
  cases b with
  | start => omega
  | @push V p r d β y t q prev f e k h o =>
    obtain ⟨g,a,b,lo,hi⟩ := lowered q
    have g' := Book.push q prev f e k h o
    have y' := one g' l w h
    have eq : q.down.take p = V.take p := q.down_same.cuts (by rw [q.down_n];omega) q.bound.le
    refine ⟨r,g,a,b,g',w,v,u,prev.bounds.1,lo,hi,by rw [eq];exact f,by rw [eq];exact e.symm,?_⟩
    rw [term_zero,eq,y'];exact o

variable {q : T.Peak p g a}

theorem Surface.live (b : Surface i j T p c α z r q) : R5PointAnchor.Live (code z) :=
  ⟨_,_,_,_,b.word⟩

theorem Surface.test (b : Surface i j T p c α z r q) :
    wt 4 T ≤ R z ↔ ∀ n, ∃ m, wt 4 (term q (n+1)) < R (child z m) := by
  constructor
  · intro l n
    have h := (lt_wt (term_step q b.book.bounds.2.2 (b.left.trans b.root) (n+1))).trans_le l
    rw [R5PointAnchor.rank_limit b.live,Ordinal.lt_iSup_iff] at h;exact h
  intro h;rw [wt_limit q b.book.bounds.2.2 (b.left.trans b.root)]
  apply Ordinal.iSup_le;intro n
  cases n with
  | zero => exact b.old.trans (R5PointAnchor.smaller b.live.ne 1).le
  | succ n => obtain ⟨_,u⟩ := h n;exact (u.trans (R5PointAnchor.smaller b.live.ne _)).le

theorem Surface.cross (b : Surface i j T p c α z r q) (bad : R z < wt 4 T) :
    ∃ n, (∀ k ≤ n, wt 4 (term q k) ≤ R z) ∧ R z < wt 4 (term q (n+1)) ∧
      ∀ m, R (child z m) < wt 4 (term q (n+1)) := by
  classical
  rw [wt_limit q b.book.bounds.2.2 (b.left.trans b.root),Ordinal.lt_iSup_iff] at bad
  have u := Nat.find_spec bad
  have p : Nat.find bad ≠ 0 := by
    intro e;rw [e] at u;exact u.not_ge (b.old.trans (R5PointAnchor.smaller b.live.ne _).le)
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero p
  rw [e] at u
  exact ⟨n,fun k l => le_of_not_gt (Nat.find_min bad (by omega)),u,
    fun m => (R5PointAnchor.smaller b.live.ne m).trans u⟩
end
end R5ZChainBill
