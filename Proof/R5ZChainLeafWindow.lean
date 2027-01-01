import R5ZChainLeafActual

/-! 由上界内的任意内容初始化；末数 23 的全族与真正可用的跨侧局部界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Payment
open OmegaY.Normalization.Scale R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
open Segment
noncomputable section
variable {T : Table} {a : ℕ} {α : Ordinal.{0}}

theorem successor (h : α < R C) : Order.succ α < R C := by
  rw [Order.succ_eq_add_one]
  exact (R5Global.Layers.Eps.Base.principal (.inr knownC.2.1)) h knownC.1

def budget (α : Ordinal.{0}) := ω ^ (α+1)+2

theorem room (h : α < R C) : ∃ k, budget α + 1 < R (child C k) ∧ Order.succ α < R (child C k) := by
  have p := R5Global.Layers.Eps.Base.principal (.inr knownC.2.1)
  have u : ω ^ (α+1) < R C := by
    have e := (isNormal_opow one_lt_omega0).strictMono (successor h)
    rw [knownC.2.1,Order.succ_eq_add_one] at e;exact e
  have m : budget α + 1 < R C := p (p u (by rw [← one_add_one_eq_two];exact p knownC.1 knownC.1)) knownC.1
  obtain ⟨k,l⟩ := Cap.room (max_lt m (successor h));exact ⟨k,max_lt_iff.mp l⟩

theorem initial (c : Segment.Closed T a) (p : 0 < a) (l : a < T.n) (h : mass T a < R C) :
    ∃ k, ∃ z : Cut, R z < R (child C (k+4)) ∧ Cover (k+1) T [a] (code z) ∧
      localRank T [a] = ω ^ mass T a ∧ localRank T [a] ≤ R z := by
  obtain ⟨k,_,u⟩ := room h
  obtain ⟨x,v⟩ := Height.obtain_rank u
  obtain ⟨z,r,d,f,t⟩ := start (v.trans_lt u)
  have q : Segment.Valid T [a] := .cons p l c .nil
  have m : Cover (k+1) T [a] (code z) := by
    rw [f];exact .cons .nil (by rw [Cap.size];omega) v t
  exact ⟨k,z,r,m,by rw [exact_cost q,cost_cons,cost_nil,zero_add],Payment.bound q m⟩

theorem leafs (n i : ℕ) :
    Segment.Valid (Blocks.B n (i+1)) [7+n*3] ∧
    localRank (Blocks.B n (i+1)) [7+n*3] = rho (row n i) := by
  have m : Segment.Valid (Blocks.B n (i+1)) [7+n*3] :=
    .cons (by omega) (by rw [Blocks.shape];omega) (Segment.closed _ _) .nil
  refine ⟨m,?_⟩
  rw [exact_cost m,cost_cons,cost_nil,zero_add,Segment.value,(Segment.cut n i).2.2.2.1]

theorem total (n : ℕ) :
    ⨆ i, localRank (Blocks.B n (i+1)) [7+n*3] = rho (left n) := by
  simp_rw [(leafs n _).2];exact Blocks.cofinal _ _ (by decide)

def Fits (T : Table) (a : ℕ) := ∃ (k : ℕ) (z : Cut), R z < R (child C (k+4)) ∧
    Cover (k+1) T [a] (code z)

theorem criterion (n : ℕ) : rho (left n) ≤ R C ↔ ∀ i, Fits (Blocks.B n (i+1)) (7+n*3) := by
  constructor
  · intro h i
    obtain ⟨k,z,r,d,_⟩ := initial (Segment.closed n (i+1)) (by omega) (by rw [Blocks.shape];omega)
      (by rw [Segment.value];exact (Segment.row_lt n i).trans_le h)
    exact ⟨k,z,r,d⟩
  intro f
  rw [← total];apply Ordinal.iSup_le;intro i
  obtain ⟨k,z,l,d⟩ := f i
  exact (Payment.bound (leafs n i).1 d).trans (l.trans (R5PointAnchor.smaller
    (by rw [Cap.cap];simp) _)).le

theorem actual (n : ℕ) (l : α < rho (left n)) (h : α < R C) :
    ∃ i, ∃ t : GeneratedExpr, OmegaY.Expansion.Dynamics.Path (row n (i+1)).val t.val ∧
    mass (R5Series.board t) (7+n*3) = α ∧ Fits (R5Series.board t) (7+n*3) ∧
    localRank (R5Series.board t) [7+n*3] = ω ^ α := by
  obtain ⟨i,t,r,c,f,u⟩ := Segment.complete n l
  have b := congrArg Table.n f;rw [Table.take_n,Blocks.shape] at b
  obtain ⟨k,z,s,d,q,_⟩ := initial c (by omega) (by omega) (by rwa [u])
  exact ⟨i,t,r,u,⟨k,z,s,d⟩,q.trans (by rw [u])⟩
end
end R5ZChain.HZY.Payment
