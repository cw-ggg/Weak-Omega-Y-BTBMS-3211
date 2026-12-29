import R5SeriesTranslate

/-! `five` 与普通对应点的完整两代。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Program
open OmegaY.PTO (rho child b)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5PointAnchor (code)

/-- 两向程序在各点的实际值，连同这两个标准点的秩相等。 -/
def Match (s : GeneratedExpr) (t : Cut) := toOrdinary s.val.val = some t.val.val ∧
    toWeak t.val.val = some s.val.val ∧ rho s = R t

theorem from_key (a : Key) : Match (Y a) (B a) := pair a

theorem top (K : ℕ) : Match (five (K+1)) (Ord.Mk (K+1)) := from_key (.five K)

theorem first_generation (K m : ℕ) : Match (wrow (K+1) m) (orow (K+1) m) := from_key (.row K m)

theorem dropY (K m : ℕ) : child (wrow K (m+1)) 0 = wrow K m := by
  apply Subtype.ext;apply Subtype.ext
  change (OmegaY.Expansion.Dynamics.next _ 0).val = _
  rw [OmegaY.Expansion.Dynamics.next_zero,wrow_more];simp

theorem dropB (K m : ℕ) : R5PointAnchor.child (orow K (m+1)) 0 = orow K m :=
  R5PointAnchor.double_zero (Ord.M_succ _ _) (Ord.M_ready _ _)

theorem second_Y (K m n : ℕ) : Match (child (wrow (K+1) m) n)
    (R5PointAnchor.child (orow (K+1) m) (if n = 0 ∧ 0 < m then 0 else n+1)) := by
  cases n with
  | zero =>
    cases m with
    | zero => exact from_key (.first K 0)
    | succ m => rw [if_pos ⟨rfl,Nat.succ_pos _⟩,dropY,dropB];exact first_generation _ _
  | succ n => rw [if_neg (by omega)];exact from_key (.inner K m n)

noncomputable def back (K m : ℕ) : ℕ → GeneratedExpr
  | 0 => match m with
    | 0 => OmegaY.PTO.root (K+2)
    | m+1 => wrow (K+1) m
  | 1 => match m with
    | 0 => child (wrow (K+1) 0) 0
    | m+1 => child (three (K+1) (m+1)) 1
  | n+2 => child (wrow (K+1) m) (n+1)

theorem second_B (K m n : ℕ) : Match (back K m n) (R5PointAnchor.child (orow (K+1) m) n) := by
  match m,n with
  | 0,0 => rw [orow,Ord.M_zero,J_zero];exact from_key (.seed K)
  | m+1,0 => rw [dropB];exact first_generation _ _
  | 0,1 => exact from_key (.first K 0)
  | m+1,1 => exact from_key (.first K (m+1))
  | m,n+2 => exact from_key (.inner K m n)

theorem bounds (K : ℕ) : b (K+2) < rho (five (K+1)) ∧ rho (five (K+1)) < b (K+3) := by
  have t := R5PointWeak.Seam.strict (t:=5) (by omega : 1 ≤ K+2) ⟨by decide,by omega⟩
  exact ⟨(t.1.trans t.2.1).trans t.2.2.1,(t.2.2.2.1.trans_lt t.2.2.2.2.1).trans t.2.2.2.2.2⟩

end R5Series.Program
