import R5ZChainZeroSplice

/-! 普通动态壳贪心跳的供体比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal Payment
noncomputable section
variable {g j : ℕ} {z y x t : Cut} {b : Expr} {cs : List Column}

variable {i u r d n : ℕ} {c a : Column} {es : List Entry}

theorem price (i g : ℕ) : Cap.price i g =
    .snoc .nil ((R5PointAnchor.bare (i+1)).snoc (g+1) .nil) := rfl

theorem lift_price (l : g < i) (p : i ≤ u) :
    raise (i+1) (u+1-(i+1)) (Cap.price i g) = Cap.price u g := by
  simp [price,R5PointAnchor.bare,raise,raiseColumn,bump,l];omega

theorem expensive (l : g < i) : TBMS.Native.cmp (Cap.price u i) (Cap.price u g) = .gt := by
  simp [price,TBMS.Native.cmp,expr_comparators,lexRun,columnCmp,R5PointAnchor.bare,
    Expr.columns,Column.entries,column_comparators,entryCmp]
  rw [show Ord.compare (i+1) (g+1) = .gt by change compareOfLessAndEq _ _ = _;simp [compareOfLessAndEq,l.le,l.ne']]

theorem cheaper (j u g : ℕ) : TBMS.Native.cmp (Cap.price u g) (Height.J (u+1) (child C j)) = .gt := by
  obtain ⟨cs,e,h⟩ := Cap.solid j
  rw [TBMS.Native.cmp,expr_comparators,Height.installed e h,price]
  simp [Expr.columns,lexRun,columnCmp,R5PointAnchor.bare,Column.entries,column_comparators,entryCmp]
  rfl

def Donor (g i : ℕ) (c : Column) :=
  ∃ r, g ≤ r ∧ r < i ∧ (Cap.pair i r).entries <+: c.entries

theorem skip (h : Donor g i c) (l : i ≤ b.columns.length) (j : ℕ) :
    ∃ H es, retain (i+1) (b.columns.length+1-(i+1)) c.entries (shell b g (child C j)).entries = (i,H) :: es := by
  obtain ⟨r,u,v,es,w⟩ := h
  rw [← w]
  change ∃ _ _, retain _ _ ((i,Cap.price i r) :: (i,Cap.price i r) :: es)
    [(b.columns.length,Cap.price b.columns.length g),(_,Height.J (b.columns.length+1) (child C j))] = _
  rcases u.eq_or_lt with rfl|k
  · simp only [retain.eq_3,lift_price v l,(cmp_eq_iff _ _).mpr rfl,cheaper,retain.eq_2]
    exact ⟨_,_,rfl⟩
  simp only [retain.eq_3,lift_price v l,expensive k,cheaper,retain.eq_2]
  exact ⟨_,_,rfl⟩
end
end R5ZChain.HZY.Zero
