import R5ZChainBillVirtual

/-! 同一末列重复装入独立材料。每个截到完整头的前缀本身都是标准点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open R5ZChain.HZY
open TBMS.Native (Column Expr)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {j : ℕ} {x y z t : Cut} {c : Column}

abbrev put (j : ℕ) (c : Column) (x : Cut) :=
  c.snoc (j+1) (Height.J ((Cap.prefixB j).columns.length+1) x)

abbrev rowCode (j : ℕ) (c : Column) (x : Cut) := (Cap.prefixB j).snoc (put j c x)

abbrev priorCol (j : ℕ) (c : Column) (x : Cut) (n : ℕ) :=
  TBMS.Floor.refine c (j+1) (List.replicate n (Height.J ((Cap.prefixB j).columns.length+1) x))

theorem next_col (j : ℕ) (c : Column) (x : Cut) (n : ℕ) :
    priorCol j c x (n+1) = put j (priorCol j c x n) x := by
  rw [priorCol,List.replicate_succ',TBMS.Floor.refine,List.foldl_append];rfl

theorem expose (j : ℕ) (c : Column) (x : Cut) (n : ℕ) :
    Height.copies (Cap.prefixB j) c (j+1) x n = rowCode j (priorCol j c x n) x :=
  congrArg (Cap.prefixB j).snoc (next_col j c x n)

theorem previous (e : code z = rowCode j (put j c x) y) :
    ∃ t : Cut, code t = rowCode j c x ∧ R t < R z := by
  have g := R5PointAnchor.gen z;rw [e] at g
  have s : R4Prefix.Path (rowCode j c x) (code z) := by
    rw [e];exact R4Prefix.heads g (by simp [put]) (List.prefix_append _ _)
  obtain ⟨t,h,l⟩ := R5PointAnchor.of_path s
  refine ⟨_,h,l.lt_of_ne ?_⟩
  intro eq
  have v := congrArg R5PointAnchor.code (Height.ordinal_eq eq)
  rw [h,e] at v
  have u := congrArg (fun a : Column => a.entries.length) (Expr.snoc.inj v).2
  simp [TBMS.Native.Column.entries] at u

theorem replace (e : code z = rowCode j c x) (l : R y < R x) (n : ℕ) :
    ∃ t : Cut, code t = rowCode j (priorCol j c y n) y ∧ R t < R z := by
  obtain ⟨t,g,w⟩ := Height.supply (b:=Cap.prefixB j) (c:=c) (r:=j+1) e l n
  rw [expose] at g;exact ⟨_,g,w⟩

theorem lower (e : code z = rowCode j c x) : R (child C j) ≤ R z := by
  apply Zero.lower;rw [e,rowCode,Expr.columns];exact List.prefix_append _ _

abbrev blank (j : ℕ) (c : Column) := (Cap.prefixB j).snoc (c.snoc (j+1) .nil)

theorem clear_last (e : code z = rowCode j c x) (l : R x = 0) : code z = blank j c := by
  rw [e,rowCode,put,Height.J,Height.nil_code l];rfl

theorem chain (e : code z = blank j c) (n : ℕ) : code (child z n) =
    Expr.ofColumns ((Cap.prefixB j).columns ++ (List.range n).map (Payment.unit
      (Cap.prefixB j).columns.length c (Payment.extra (Cap.prefixB j) c))) := by
  apply R5PointAnchor.next_code;rw [e,blank,← Cap.size j];exact Payment.cut (by rw [Cap.size];omega) c n
end
end R5ZChainBill
