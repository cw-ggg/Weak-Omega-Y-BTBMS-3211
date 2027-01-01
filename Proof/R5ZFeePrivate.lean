import R5ZFeeLowLink
/-! 未满主价后按实际低接点再收费。整块相同才能越过，不要求已经抵达 X 的列有后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Failure
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A B : Table} {g H h K : Addr}
  {m q r d x j i n : ℕ} {R : Receipts α} {X Y : List ℕ}

/-- 若源在某一对照格有严格较高的要求而其后各格无反向首差，预报就不可能在这里只小不大。 -/
def Loss (A B : Table) (q d j : ℕ) := ∃ x i g, q ≤ i ∧ x ≤ j ∧ A g i x ∧
    ¬ A (g.map (push q d)) (i+d) (x+d) ∧
    ∀ k h, i+d < k → k < x+d → A h k (x+d) → B h k (x+d)

theorem no_loss (w : Forecast A B q d j) : ¬ Loss A B q d j := by
  rintro ⟨x,i,g,t,k,e,n,y⟩
  have a := w.matchAll.carry (Nat.lt_succ_of_le k) e
  have v := Table.lt e
  rw [push_right t,push_right (t.trans v.le)] at a
  obtain ⟨i',g',l,u,b,z⟩ := w.through k (Nat.add_lt_add_right v d) a n
  exact z (y i' g' l u b)

def returnLow (prior incoming : List (Letter α)) (D : List (Slot α)) :=
  if incoming = prior then D else []

/-- 两个相同价的真实私段在同一位置结束。后面若有转交则按 (7.2) 之后的低接规则取够额一侧。 -/
def Connect (R : Receipts α) (A B : Table) (q d r : ℕ) (H : Addr) :=
  (R.atRow r H).later = [] ∨ ∃ x h P Q V W,
    LowLink A r x H h ∧ LowLink A (r+d) (x+d) H (h.map (push q d)) ∧
    (∀ u, r+1 < u → u < x → Agree (col B (u+d)) (col A (u+d)) (u+d)) ∧
    (∀ X, Trace (col A x) x (H ≤ ·) X →
      (R.atRow r H).later = returnLow P Q (R.paid A x (H ≤ ·) X)) ∧
    (∀ Y, Trace (col A (x+d)) (x+d) (H ≤ ·) Y →
      (R.atRow (r+d) H).later = returnLow V W (R.paid A (x+d) (H ≤ ·) Y) ∧ (Y ≠ [] → W = V))

theorem Connect.forward (e : Connect R A B q d r H) (w : Forecast A B q d j)
    (c : Accounts R A q d j) (f : First A q d j) (o : A.Ordered) (start : A h q (q+d))
    (p : Entry A q d j r m H) (n : r+1 < j) (ih : Later R A q d j r H) :
    cutTail (R.name q) (R.atRow r H).later ≤ cutTail (R.name (q+d)) (R.atRow (r+d) H).later := by
  rcases e with z|⟨x,t,P,Q,V,W,a,b,s,x1,x2⟩
  · rw [z,cutTail];exact nilLe _
  have k : x ≤ j := le_of_not_gt fun l => w.strict.2 (s _ n l)
  obtain ⟨X,Y,v,y,u⟩ := a.traces w p k b
  have z : Position A q d j r x H :=
    ⟨Table.lt a.atRoot.bit,k,a.ceiling p.left p.old,b.ceiling p.right p.old⟩
  obtain ⟨u2,b2⟩ := x2 _ y
  rw [x1 _ v,u2,returnLow,returnLow]
  by_cases l : Q = P
  · rw [if_pos l]
    have z' := z.transfer f o start p c ih v y u
    by_cases ky : Y = []
    · subst Y
      simp only [Receipts.paid,ite_self]
      exact z'
    rw [if_pos (b2 ky)];exact z'
  rw [if_neg l,cutTail];exact nilLe _

namespace Pieces
variable {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {T : Receipts (Packet γ β ν)} {z : ℕ → Material γ β ν}

/-- 资料记录的是副列低片，不是整组的费用。 -/
structure Readable (T : Receipts (Packet γ β ν)) (z : ℕ → Material γ β ν) : Prop where
  names : ∀ i, T.name i = high i
  prices : ∀ i, T.packet i = bill (z i)
  order : ∀ i, Legal (z i)

def Late (q : ℕ) (s : Material γ β ν) :=
  ∃ a V, (ofLex s).1 = a :: V ∧ 2*q ≤ (ofLex (ofLex (head a)).1).1

/-- 仅剩私段内部的局部检验。饱和或首棵有晚支撑时须定位原生反向格。
    两份低私料同形时才用到私段后的第一真低接。 -/
structure Layout (T : Receipts (Packet γ β ν)) (z : ℕ → Material γ β ν)
    (A B : Table) (q d j : ℕ) : Prop where
  unsupported : ∀ ⦃r m H g⦄, Couple T A q d j r m H g →
    T.plus (r+1) ∨ Late q (z (r+1)) → Loss A B q d j
  pieces : ∀ ⦃r m H g⦄, Couple T A q d j r m H g → ¬ T.plus (r+1) → ¬ Late q (z (r+1)) →
    z (r+d+1) < z (r+1) → Loss A B q d j
  same : ∀ ⦃r m H g⦄, Couple T A q d j r m H g → ¬ T.plus (r+1) → ¬ Late q (z (r+1)) →
    z (r+1) = z (r+d+1) → Connect T A B q d r H

theorem Layout.rule (L : Layout T z A B q d j) (v : Readable T z) (w : Forecast A B q d j)
    (c : Accounts T A q d j) (f : First A q d j) (o : A.Ordered) (start : A h q (q+d)) :
    PrivateRule T A q d j := by
  intro r m H g b ih
  obtain ⟨u,y⟩ := not_or.mp (mt (L.unsupported b) (no_loss w))
  have e : Unfilled T r (T.name q) := by
    refine ⟨u,?_⟩
    rw [v.prices,v.names]
    exact lt_of_not_ge fun t => y (touches.mp t)
  refine ⟨e,?_⟩
  rw [v.prices,v.prices]
  rcases (le_of_not_gt (mt (L.pieces b u y) (no_loss w))).eq_or_lt with k|k
  · exact .inr ⟨congrArg bill k,(L.same b u y k).forward w c f o start b.entry b.next ih⟩
  exact .inl (bill_strict (v.order _) k)

theorem first (v : Readable T z) (f : First A q d j) (o : A.Ordered) (start : A h q (q+d))
    (c : Accounts T A q d j) (L : ∀ B, Forecast A B q d j → Layout T z A B q d j)
    (p : LastPaid A q m H) (t : 0 < H.deg) (miss : ¬ A H q (q+d)) :
    T.owed q m H ≤ T.owed (q+d) m H := by
  obtain ⟨_,w⟩ := f.forecast
  exact c.first f o start ((L _ w).rule v w c f o start) p t miss

end Pieces
end
end R5Z.Fee
