import R5ZFeeOuterCompose
/-! §11.3. 目标底树先尽，或首次低孩子只取最低时，可以在该列以前截断。 -/
set_option autoImplicit false
namespace R5Z.Outer
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A : Table} {p d i x k : ℕ} {h : Addr}

theorem record_above (y : A h i x) : ∃ a ∈ records A x, entry i h ≤ a := by
  obtain ⟨j,_,b,m⟩ := last_on (P:=fun j => A h j x) ⟨i,Table.lt y,y⟩
  have q : OY.Pays (col A x) h j := ⟨b,fun ⦃_⦄ r => m _ (Table.lt r) r⟩
  obtain ⟨g,r,t⟩ := OY.record_of_paid (A.fits x) q
  refine ⟨entry j g,(has _).mpr r,Prod.Lex.le_iff.mpr ?_⟩
  exact (q.2 y).lt_or_eq.imp_right fun e => ⟨e,t⟩

def Lower (A : Table) (p d x : ℕ) :=
  ∃ i h, A h i x ∧ ∀ j g, A g j (x+d) → entry j g < moved p d (entry i h)

/-- 目标已经退出所有不早于着落点的父格。 -/
theorem exit (b : A h p x) (e : ∀ j g, A g j (x+d) → j < p+d) : Lower A p d x := by
  refine ⟨p,h,b,fun j g y => Prod.Lex.lt_iff.mpr (.inl ?_)⟩
  exact (e _ _ y).trans_eq (push_at p d).symm

/-- 目标最多在着落点付一笔低额。源在更晚格有边或在首锚付得更高。 -/
theorem low (b : A h i x) (l : p ≤ i)
    (e : ∀ j g, A g j (x+d) → j ≤ p+d)
    (m : p = i → ∀ g, A g (p+d) (x+d) → g < h.map (push p d)) : Lower A p d x := by
  refine ⟨i,h,b,?_⟩
  intro j g y
  apply Prod.Lex.lt_iff.mpr
  change j < push p d i ∨ j = push p d i ∧ g < h.map (push p d)
  rw [push_right l]
  have a := e _ _ y
  rcases lt_or_eq_of_le (show j ≤ i+d by omega) with t|t
  · exact .inl t
  exact .inr ⟨t,m (by omega) g (by rwa [show p+d=j by omega])⟩

theorem Lower.strict (b : Lower A p d x) : records A (x+d) < (records A x).map (moved p d) := by
  obtain ⟨i,h,y,m⟩ := b
  obtain ⟨a,t,q⟩ := record_above y
  apply sorted_lt (a:=moved p d a) (sorted _ _)
  · rw [List.pairwise_map];exact (sorted _ _).imp fun w => moved_strict p d w
  · exact fun z => (m _ _ ((has _).mp z).bit).not_ge ((moved_strict p d).monotone q)
  · exact List.mem_map.mpr ⟨a,t,rfl⟩
  exact fun z u r => ((m _ _ ((has _).mp u).bit).not_ge
    (((moved_strict p d).monotone q).trans r.le)).elim

theorem cut_iff {α : Type} [LinearOrder α] {a b : List α} (l : k < a.length)
    (r : k < b.length) (e : a[k] < b[k]) : a < b ↔ a.take k < b := by
  induction k generalizing a b with
  | zero =>
    cases a with
    | nil => contradiction
    | cons x a =>
      cases b with
      | nil => contradiction
      | cons y b => exact iff_of_true (List.cons_lt_cons_iff.mpr (.inl e)) (List.nil_lt_cons _ _)
  | succ k ih =>
    cases a with
    | nil => contradiction
    | cons x a =>
      cases b with
      | nil => contradiction
      | cons y b =>
        simp only [List.length_cons,Nat.succ_lt_succ_iff] at l r
        rw [List.take_succ_cons,List.cons_lt_cons_iff,List.cons_lt_cons_iff,ih l r e]

/-- 首次退出以后的实列仍在原表里，判定字只保留此前的列。 -/
def Stop (A : Table) (p d k : ℕ) := A.n ≤ p+1+k+d ∨ Lower A p d (p+1+k)

theorem stop_iff (s : Stop A p d k) :
    after A (p+d) < forecast A p d ↔ (after A (p+d)).take k < forecast A p d := by
  by_cases e : (after A (p+d)).length ≤ k
  · rw [List.take_of_length_le e]
  have a := after_len (A:=A) (p:=p+d)
  have b := forecast_len (A:=A) (p:=p) (d:=d)
  apply cut_iff (by omega) (by omega)
  rw [actual,expected]
  exact (s.resolve_left (by omega)).strict

theorem anchor_cut (o : A.Ordered) (r : A.Return p (p+d)) (u : 0 < d) (t : p+d < A.n)
    (s : Stop A p d k) :
    (∀ j, ¬ A.Over p d j) ↔ (after A (p+d)).take k < forecast A p d :=
  (anchor o r u t).trans (stop_iff s)

end R5Z.Outer
