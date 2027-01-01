import R5ZFeeRelativeDigit
/-! 由原始表格验内部返回，越界列仍按严格记录及移动后的行地址计算。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

def ret (G : Grid) (q z : ℕ) := (G q ++ G z).all fun a =>
  decide (a.2 < q → (a ∈ G q ↔ a ∈ G z))

def rest (G : Grid) (n q : ℕ) := (List.range' (q+1) (n-(q+1))).map (symbol G)

def check (G : Grid) (n b : ℕ) := (List.range n).all fun q => (List.range n).all fun d =>
  if b ≤ q ∧ 0 < d ∧ q+d < n ∧ ret G q (q+d) then decide (
    rest G n (q+d) < (rest G n q).map (List.map (moved q d))) else true

theorem inside (b : A.bit = bit G) (l : A.n = n) (o : A.Ordered)
    (rec : ∀ j < n, (symbol G j).Pairwise (· > ·)) (a : check G n r) : Local A r := by
  have tail (q) : after A q = rest G n q := by
    rw [after,l,rest]
    refine List.map_congr_left fun j t => record b _ (rec _ ?_)
    have := List.mem_range'_1.mp t;omega
  intro q d j z h
  obtain ⟨v,t⟩ := over_root h
  rw [check,List.all_eq_true] at a
  have k := a q (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at k
  apply (Outer.anchor o v h.width t).mpr _ j h
  rw [forecast,tail,tail]
  have p := k d (List.mem_range.mpr (by omega))
  suffices ret G q (q+d) by
    rw [if_pos ⟨z,h.width,by omega,this⟩] at p;exact of_decide_eq_true p
  rw [ret,List.all_eq_true]
  rintro ⟨g,i⟩ _
  apply decide_eq_true
  intro y
  have w := v (h:=g) y
  rw [b] at w;exact w
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
