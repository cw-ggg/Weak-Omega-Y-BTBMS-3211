import R5ZChainLeafGate

/-! 上界的接入点，限制到已付费序列末端的一次真实正展开。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChain.HZY.Payment
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open R5PointAnchor (child code)
open R5TriProbe (R)
open Ordinal Segment
noncomputable section
local notation "B" => R5Series.board
variable {z t : Cut} {g j n i k : ℕ} {u v : State}

theorem along (h : Relation.ReflTransGen Segment.Step u v) (q : Segment.Valid v.1 v.2)
    (d : Cover g v.1 v.2 (code z)) : ∃ t, R t ≤ R z ∧ Segment.Valid u.1 u.2 ∧ Cover g u.1 u.2 (code t) := by
  induction h generalizing z with
  | refl => exact ⟨z,le_rfl,q,d⟩
  | tail _ e ih =>
    obtain ⟨w,l,m⟩ := simulate q d e
    obtain ⟨t,h,r,s⟩ := ih (Segment.move q e).1 m
    exact ⟨t,h.trans l.le,r,s⟩

def Receipt (n i j k : ℕ) (t : Cut) :=
  ∃ b s, Drain k (row n (i+1)) (7+n*3) (terminal n i k) b ∧
    Relation.ReflTransGen Segment.Step (B (terminal n i k),b::s) (Blocks.B n (i+1),[7+n*3]) ∧
    Segment.Valid (B (terminal n i k)) (b::s) ∧ Cover (j+1) (B (terminal n i k)) (b::s) (code t)

theorem paid (l : Order.succ (rho (row n i)) < R (child C j)) :
    ∃ z, R z < R (child C (j+4)) ∧ Cover (j+1) (Blocks.B n (i+1)) [7+n*3] (code z) ∧
      ∀ k, ∃ t, R t ≤ R z ∧ Receipt n i j k t := by
  obtain ⟨x,r⟩ := Height.obtain_rank l
  obtain ⟨z,u,d,w,h⟩ := start (r.trans_lt l)
  have m : Cover (j+1) (Blocks.B n (i+1)) [7+n*3] (code z) := by
    rw [w];exact .cons .nil (by rw [Cap.size];omega) (y:=x) (by rw [Segment.value];exact r) h
  refine ⟨z,u,m,?_⟩
  intro k
  obtain ⟨b,q⟩ := end_at n i k
  have a := (leafs n i).1;rw [← Blocks.board_eq] at a
  obtain ⟨s,f⟩ := q.trace a
  rw [row,Blocks.board_eq] at f
  obtain ⟨t,y,o,p⟩ := along f (leafs n i).1 m
  exact ⟨_,y,b,s,q,f,o,p⟩

theorem exposed (r : Receipt n i j k t) :
    ∃ a y, R y = 1 ∧ j+1+1 < a.columns.length ∧ Ready t a (j+1) y := by
  obtain ⟨b,s,u,_,_,c⟩ := r
  obtain ⟨a,y,_,l,q,h⟩ := expose c
  rw [mass,R5Series.wt_empty u.data.2.1.le,Order.succ_eq_add_one,zero_add] at q
  exact ⟨a,y,q,l,h⟩

def Reserve (n i j : ℕ) := budget (rho (row n i)) + 1 < R (child C j) ∧
    Order.succ (rho (row n i)) < R (child C j)

theorem offers (h : rho (row n i) < R C) :
    ∃ j, Reserve n i j ∧ ∀ k, ∃ t, R t < R (child C (j+4)) ∧ Receipt n i j k t := by
  obtain ⟨j,u,v⟩ := room h
  obtain ⟨z,r,_,f⟩ := paid v
  refine ⟨j,⟨u,v⟩,?_⟩
  intro k;obtain ⟨t,l,p⟩ := f k;exact ⟨t,l.trans_lt r,p⟩

/-- 尚需在空宿主的第一正支处跨侧支付。 -/
def High (n : ℕ) := ∀ i j, Reserve n i j → ∀ k t, R t < R (child C (j+4)) →
    Receipt n i j k t → rho (gate n i k) ≤ R t

theorem extend (h : rho (row n i) < R C) (p : High n) : rho (row n (i+1)) < R C := by
  obtain ⟨j,v,f⟩ := offers h
  rw [← gate_rank]
  refine lt_of_le_of_lt (Ordinal.iSup_le ?_) (R5PointAnchor.smaller Cap.active.ne (j+4))
  intro k;obtain ⟨t,l,r⟩ := f k
  exact (p i j v k t l r).trans l.le

theorem upper (b : rho (row n 0) < R C) (p : High n) : rho (left n) ≤ R C := by
  rw [left,← Blocks.cofinal _ _ (by decide)]
  apply Ordinal.iSup_le;intro i
  suffices q : rho (row n i) < R C from q.le
  induction i with
  | zero => exact b
  | succ i ih => exact extend ih p

theorem leaf (b : rho (branch 0 0) < R C) (p : High 0) :
    OmegaY.Normalization.Bridge.ry (OmegaY.Normalization.Bridge.read (left 0).val) ≤ R C ∧
    rho (left 0) < R (child K 1) ∧ rho (left 0) < R K ∧ rho (left 0) < R U := by
  have q : row 0 0 = branch 0 0 := Subtype.ext (Subtype.ext ((Blocks.zero 0).trans (formula 0 0).symm))
  have m := transfer.mpr (upper (by rw [q];exact b) p)
  exact ⟨m,from_leaf m⟩

theorem double_test : rho (left 0) = R D ↔
    (∀ i k, ∃ j, rho (gate 0 i k) < R (child D j)) ∧
    (∀ j, ∃ i k, R (child D j) < rho (gate 0 i k)) := by
  constructor
  · intro h
    constructor
    · intro i k
      have l := (bounds 0 i k).2.trans (row_lt 0 (i+1))
      rw [h,R5PointAnchor.rank_limit Height.active,Ordinal.lt_iSup_iff] at l;exact l
    intro j
    have l := R5PointAnchor.smaller Height.active.ne j
    rw [← h,← gate_total,Ordinal.lt_iSup_iff] at l
    obtain ⟨i,f⟩ := l;exact ⟨i,Ordinal.lt_iSup_iff.mp f⟩
  rintro ⟨l,r⟩
  rw [← gate_total,R5PointAnchor.rank_limit Height.active]
  apply le_antisymm
  · apply Ordinal.iSup_le;intro i;apply Ordinal.iSup_le;intro k
    obtain ⟨j,q⟩ := l i k;exact q.le.trans (Ordinal.le_iSup _ j)
  apply Ordinal.iSup_le;intro j
  obtain ⟨i,k,q⟩ := r j
  exact (q.le.trans (Ordinal.le_iSup (fun k => rho (gate 0 i k)) k)).trans (Ordinal.le_iSup _ i)
end
end R5ZChain.HZY.Payment
