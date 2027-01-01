import R5ZFeeTreePacket
import R5ZFeeTreeGrid
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Example
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer Cert
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
open R5ZStableEntryY
open Classical
variable {A : Table} {s : Expr} {i m x y : ℕ}

def branches (i : ℕ) := (List.range' (i+1) (ystop word i-(i+1))).filter fun j => decide (parent j = i)

theorem kids (e : s.val = word) (b : (code s).bit = Cert.bit grid) (l : 2 < i) (k : i < 9) :
    children (code s) i = branches i := by
  have z : len s = 9 := by rw [len,e];rfl
  have r := (code_n _).trans z
  have o := code_order s
  have a := relative (s:=s) (by rw [e];rfl)
  have p := (plain b r).bare a o
  have t := end_at (ystop_range (s:=s) (by omega : i < len s))
  rw [e] at t
  have u := (inside (s:=s) (by omega : i < len s)).2
  rw [children,roots,branches,←t]
  apply List.filter_congr
  intro j y
  have := List.mem_range'_1.mp y
  have f : 2 < j := by omega
  have g : j < 9 := by omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  refine ⟨fun d => (direct b f g d).symm,fun w => ?_⟩
  obtain ⟨_,m,_,d,_⟩ := p f (by omega)
  rwa [←w,←direct b f g d]
theorem sorted (e : s.val = word) (b : (code s).bit = Cert.bit grid) : Sorted (code s) := by
  have z : len s = 9 := by rw [len,e];rfl
  have v := (code_n _).trans z
  intro x y m a p q w
  have l := a.trans_lt p.1.left
  have l' := a.trans_lt q.1.left
  have u := (Table.bound p.1.choose_spec).trans_eq v
  have u' := (Table.bound q.1.choose_spec).trans_eq v
  have d := (direct b l u p).symm.trans (direct b l' u' q)
  have eq := end_at (ystop_range (s:=s) (by omega : x < len s))
  rw [e,w] at eq
  have H (i : ℕ) (a : 2 < i) (k : i < 9) := head b v (code_order _) (relative (by rw [e];rfl)) a k
  have t : ∀ i ∈ List.range' 3 6, ystop word i < 9 → parent i = parent (ystop word i) →
      (i = 3 ∧ ystop word i = 5) ∨ (i = 7 ∧ ystop word i = 8) := by decide +kernel
  rw [eq] at u' d ⊢
  rcases t x (List.mem_range'_1.mpr (by omega)) u' d with ⟨rfl,_⟩|⟨rfl,_⟩
  · change ∃ strict, Compare (code s) [5] [3] strict
    refine ⟨true,.high ?_ ?_⟩
    · rw [H 5 (by decide) (by decide), H 3 (by decide) (by decide)];rfl
    rw [kids e b (by decide) (by decide), kids e b (by decide) (by decide)]
    change Compare (code s) [6] [4] true
    apply Compare.charge
    rw [H 6 (by decide) (by decide),H 4 (by decide) (by decide)]
    exact bare_step (by decide +kernel)
  change ∃ strict, Compare (code s) [8] [7] strict
  refine ⟨false,.next ?_ ?_ .empty⟩
  · rw [H 8 (by decide) (by decide),H 7 (by decide) (by decide)];rfl
  rw [kids e b (by decide) (by decide), kids e b (by decide) (by decide)]
  exact .empty
theorem from_packet : ∃ s : Expr, s.val = word ∧ Plain (code s) ∧ Sorted (code s) ∧
    FirstFrom (code s) 2 5 1 6 ∧ Review s 5 1 6 publicRow := by
  obtain ⟨s,e,b,r⟩ := real
  have z : (code s).n = 9 := by rw [code_n,len,e];rfl
  have a : s.val.take 3 = [1,2,4] := by rw [e];rfl
  have h := plain b z
  have d := sorted e b
  have f := fail b (code_order _) z r
  have u := packet_order (relative a) (code_order _) h d
  have y := (has (entry 5 publicRow)).mp (show entry 5 publicRow ∈ records (code s) (5+1)
      by rw [r _ (by decide)];decide +kernel)
  have top : SlotMax (code s) (5+1) 5 publicRow := ⟨y.bit,fun ⦃_⦄ k => y.top k⟩
  have p : publicAt (code s) 5 := .inr (by rw [b,Cert.bit];decide +kernel)
  exact ⟨s,e,h,d,f,review a f top public_lt p (scan_iff.mpr u)⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Example
