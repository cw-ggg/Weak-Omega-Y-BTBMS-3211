import R5ZChainStopLow

/-! 保留整表阈值。高切的第一张超界表可用虚拟峰恢复上一标记。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open Ordinal
variable {T V U : Table} {r a p n : ℕ} {g : Addr} {κ : Ordinal.{0}}

/-- 刚越过阈值的早切接缝，只保留这一份的第一列。 -/
def Seam (κ : Ordinal.{0}) (U : Table) : Prop :=
  ∃ T : Table, ∃ r p, ∃ q : T.Peak p (bare r 0) r, ∃ n,
    4 ≤ r ∧ Sources T ∧ T.n = p+1 ∧ Grove r (T.take p) ∧ wt 4 (term q n) ≤ κ ∧
    U = (term q (n+1)).take (border p r n+1)

def Origin (κ : Ordinal.{0}) (U : Table) : Prop :=
  wt 4 U ≤ κ ∨ (∃ r p g a, ∃ q : U.Peak p g a, Low κ U r q) ∨ Seam κ U

structure Stage (κ : Ordinal.{0}) (T : Table) (r : ℕ) : Prop where
  left : 4 ≤ r
  body : Grove r T
  origin : Origin κ (T.take (r+1))

theorem Stage.inner (h : Stage κ T r) (e : Edge (r+1) V T) (f : Grove r V) : Stage κ V r :=
  ⟨h.left,f,by rw [stable (.single e)];exact h.origin⟩

theorem next_origin (q : T.Peak p (bare r 1) r) (w : T.n = p+1) (l : 4 ≤ r)
    (b : Grove r (T.take p)) (u : wt 4 (term q n) ≤ κ) : Stage κ (term q (n+1)) (border p r n) := by
  have h := (shifted_body q l b (n+1)).1
  rw [next_root q.left] at h
  refine ⟨(l.trans q.left.le).trans (border_ge _ _ _),h,Or.inr (Or.inl ?_)⟩
  obtain ⟨V,v,y,z⟩ := seam q w n
  rw [← z]
  obtain ⟨g,a,t,d,_⟩ := lowered v
  have e : v.down.take (border p r n) = term q n :=
    (v.down_same.cuts (by rw [v.down_n];omega) v.bound.le).trans y
  have m : v.down (bare (rootAt r p n) 0) (rootAt r p n) (border p r n) :=
    v.edge_iff.mpr ⟨Loc.head _ _ _,bare_mono _ (by decide : 0 < 1)⟩
  refine ⟨_,_,_,_,t,v.down_n,l.trans (Nat.le_add_right _ _),d,?_,m,?_,by rw [e];exact u⟩
  · exact ((v.right_iff d).mp t.bit).2
  rw [e];exact (shifted_body q l b n).1

theorem Low.step {q : T.Peak p g a} (b : Low κ T r q) (o : Sources T) (u : wt 4 (term q n) ≤ κ) :
    ∃ s, Stage κ (term q (n+1)) s := by
  have l := b.left
  rcases b.root.eq_or_lt with e|e
  · have k := b.early e
    subst a g
    have h := (shifted_body q l b.body (n+1)).1
    rw [next_root q.left] at h
    exact ⟨_,(l.trans q.left.le).trans (border_ge _ _ _),h,.inr (.inr ⟨_,_,_,q,n,l,o,b.width,b.body,u,rfl⟩)⟩
  refine ⟨r,l,b.late o e _,Or.inl ?_⟩
  rw [term_cut q _ (e.le.trans_lt q.left |> Nat.succ_le_of_lt),← take_take T (e.le.trans_lt q.left |> Nat.succ_le_of_lt)]
  exact (monotone (R5ZChainContinue.truncate (by omega) (by rw [take_n];have := q.left;have := q.bound;omega)) le_rfl).trans b.paid
end R5ZChainStop
