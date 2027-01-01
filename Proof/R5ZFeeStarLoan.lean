import R5ZFeeStarHidden
/-! 紧后借价发生在同一完整地址。两侧分别按原表重查，兼有反向恢复。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i j m n : ℕ} {g h H P : Addr}
local notation "μ" => push q d

theorem scope_move (s : A.Slide B q d n) (l : x < n) (u : q ≤ i) (k : i < j) (y : j ≤ x) :
    Scope B (i+d) (j+d) (x+d) ↔ Scope A i j x := by
  have a := u.trans_lt k
  have e := direct s (y.trans_lt l) a i
  have v := below s l (a.trans_le y) j
  rw [push_right u] at e
  rw [push_right a.le] at v
  rw [Scope,Scope,Inside,Inside,e,v,Nat.add_right_cancel_iff]

theorem loan_move (s : A.Slide B q d n) (l : x+1 < n) (u : q ≤ i)
    (c : CopyAt A B q d x) (p : LastPaid A x m h) :
    Loan B (i+d) (x+d) (h.map (μ)) ↔ Loan A i x h := by
  have v := c.root.left
  have lt : x < n := by omega
  have y := (peak_iff c).mpr p
  have z := Table.pos p.paid.1
  rw [Loan,Loan,and_iff_right (show ∃ m, LastPaid B _ m _ from ⟨_,y⟩),
    and_iff_right (show ∃ m, LastPaid A _ m _ from ⟨_,p⟩),Addr.deg_map]
  apply and_congr_right
  intro t
  rw [show x+d+1 = x+1+d by omega,← push_right (d:=d) u,owner_map s l (by omega) z t,push_right u]
  apply and_congr_left
  intro _
  have eq : ∀ j, i < j → j ≤ x →
      ((Scope B (i+d) (j+d) (x+d) ∧ main B (j+d) (h.map (μ)) ≠ none ∧ j+d ≠ x+d ∧
       ¬ Inside B (j+d) (x+1+d)) ↔
      (Scope A i j x ∧ main A j h ≠ none ∧ j ≠ x ∧ ¬ Inside A j (x+1))) := by
    intro j k b
    have e := u.trans_lt k
    have a := below s l (by omega) j
    rw [push_right e.le] at a
    rw [scope_move s lt u k b,main_move s (b.trans_lt lt) e z t,Inside,Inside,a]
    simp
  constructor
  · rintro ⟨j,e⟩
    have f := e.1.1.1.left
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    have w : k+d ≤ x+d := e.1.2.elim Eq.le (fun b => b.left.le)
    exact ⟨_,(eq k (by omega) (by omega)).mp e⟩
  rintro ⟨j,e⟩
  exact ⟨_,(eq j e.1.1.1.left (e.1.2.elim Eq.le (fun b => b.left.le))).mpr e⟩

def Borrow (A : Table) (j : ℕ) := ∃ i h, Loan A i (j-1) h

theorem borrow_move (s : A.Slide B q d n) (l : x+1 < n) (c : CopyAt A B q d x)
    (r : CopyAt A B q d (x+1)) : Borrow B (x+1+d) ↔ Borrow A (x+1) := by
  obtain ⟨_,b⟩ := c.root
  obtain ⟨m,h,p,_⟩ := lastPaid b
  have y := (peak_iff c).mpr p
  rw [Borrow,Borrow,show x+1+d-1=x+d by omega,Nat.add_sub_cancel]
  constructor
  · rintro ⟨j,H,e⟩
    obtain ⟨_,k⟩ := e.1
    obtain rfl := (k.unique y).2
    have h' := r.moved
    rw [show x+1+d=x+d+1 by omega] at h'
    have t := e.2.2.2.1.2 h'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    exact ⟨i,h,(loan_move s l (by omega : q ≤ i) c p).mp e⟩
  rintro ⟨i,H,e⟩
  obtain ⟨_,k⟩ := e.1
  obtain rfl := (k.unique p).2
  exact ⟨_,_,(loan_move s l (e.2.2.2.1.2 r.root) c p).mpr e⟩
end R5Z.Failure.FeeStar
