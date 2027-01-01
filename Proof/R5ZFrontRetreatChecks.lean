import R5ZFrontRetreat
import R5ZFrontRetreatExample

/-! A genuine successful, nonempty public comparison. Neither a global
    permission test nor a preexisting subtree bound is used. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x q d m : ℕ} {g : Addr} {σ : Atlas}

theorem low_payment (u : EndPrice σ A (x+d)) (p : LastPaid A (x+d) m g) (z : g.deg = 0)
    (w : ∀ a ∈ FeeStar.rows A (x+d), available A q d x a) : Supply σ A q d x := by
  refine ⟨_,rows_asc _ _,w,.inl ⟨m,g,_,[(g,m)],p,end_row p,?_,?_⟩⟩
  · change List.Forall₂ (· ≤ ·) (frontSlots (fees σ A).toSheet A (x+d) g) (frontSlots _ _ _ _)
    generalize frontSlots (fees σ A).toSheet A (x+d) g = L
    induction L with
    | nil => exact .nil
    | cons _ _ ih => exact .cons le_rfl ih
  have y := (u p).2
  rw [Receipts.final,if_pos z] at y ⊢
  have l := (consLe.mp y).elim le_of_lt (fun t => t.1.le)
  exact .cons l .nil

namespace Check
open Cert
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

def table : Grid := fun j => if j < 5 then Sample.grid false j else
  if j = 5 then Sample.cells 4 ++ Sample.cells 3 ++ Sample.cells 2 ++ base else []

theorem real : ∃ s : Expr, s.val = [1,2,4,9,19,35] ∧ (code s).bit = Cert.bit table := by
  have v : ∀ j, Cert.test table 6 j := by
    intro j
    by_cases l : j < 6
    · have a : (List.range 6).all (Cert.test table 6) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr l)
    have r : table j = [] := by rw [table,if_neg (by omega),if_neg (by omega)]
    simp [Cert.test,domTest,r]
  have a : ∀ j ∈ List.range 6, weightCheck table Sample.wt j = true ∧ (table j).Nodup := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b⟩
  rw [digits b ((code_n _).symm.trans l) (W:=Sample.wt) (by simpa using a) rfl]
  decide +kernel

variable (b : A.bit = Cert.bit table)
include b

theorem last : LastPaid A 5 4 publicRow := by
  have e : ∀ a ∈ table 5, a.1 ≤ publicRow := by decide +kernel
  refine ⟨⟨by rw [col,b,Cert.bit];decide +kernel,fun ⦃_⦄ y => Nat.lt_succ_iff.mp (Table.lt y)⟩,?_⟩
  intro i h v;rw [b] at v;exact e (h,i) v

theorem available_rows : ∀ a ∈ FeeStar.rows A (4+1), available A 3 1 4 a := by
  rintro ⟨g,i⟩ k
  have p : Pays (col A 5) g i := mem_rows.mp k
  have w := p.1
  have m : ∀ a ∈ table 5, (a.1,4) ∈ table 5 ∧ (a.1,3) ∈ table 4 ∧ a.1.map (push 3 1) = a.1 := by
    decide +kernel
  obtain ⟨y,z,t⟩ := m (g,i) (by rw [col,b] at w;exact w)
  obtain rfl : i = 4 := le_antisymm (Nat.lt_succ_iff.mp (Table.lt p.1)) (p.2 (by rw [col,b];exact y))
  refine ⟨Table.loc p.1,(g,3),mem_rows.mpr ⟨by rw [col,b];exact z,
    fun ⦃_⦄ h => Nat.lt_succ_iff.mp (Table.lt h)⟩,rfl,?_⟩
  have u := Round.same (pushMono 3 1) (Table.valid p.1)
  rw [show g.map (push 3 1) = g from t] at u;exact u

theorem live : Live A 3 1 publicRow := by
  have t : Cert.ret table 3 4 := by decide +kernel
  have l : A.Return 3 4 := by
    intro g x l
    rw [b];unfold Cert.bit
    rw [ret,List.all_eq_true] at t
    exact ⟨fun a => (of_decide_eq_true (t (g,x) (List.mem_append.mpr (.inl a))) l).mp a,
      fun a => (of_decide_eq_true (t (g,x) (List.mem_append.mpr (.inr a))) l).mpr a⟩
  have y : A publicRow 3 4 := by rw [b,Cert.bit];decide +kernel
  have h : ∀ a ∈ table 4, a.2 = 3 → a.1 ≤ publicRow := by decide +kernel
  refine ⟨by decide,⟨by decide,l.symm,by intros;omega⟩,⟨y,?_⟩,y,?_,.inr ?_,?_⟩
  · intro g u;rw [b] at u;exact h (g,3) u rfl
  all_goals rw [b,Cert.bit];decide +kernel

theorem only (l : A.n = 6) (w : Live A q d g) : q = 3 ∧ d = 1 := by
  have t := w.last.earlier
  have v := Table.bound w.copy
  have u := w.base
  suffices q ≠ 2 by omega
  rintro rfl
  have k : A Sample.highRow 2 (2+d) := by
    rw [b,Cert.bit]
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> decide +kernel
  have h := w.top.high k
  have x : ∀ a ∈ table (2+d+1), a.2 = 2+d → a.1 < Sample.highRow.map (push 2 d) := by
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> decide +kernel
  have p := w.copy
  rw [b] at p
  exact (x (_,_) p rfl).not_ge ((shiftMono 2 d).monotone h)

omit b in
theorem unique_digits {s : Expr} (e : s.val = [1,2,4,9,19,35]) :
    Neighbours (code s) ∧ EqualSorted (code s) := by
  have v ⦃i j⦄ (v0 : 2 ≤ i) (l : i < j) (u : j < (code s).n) (p : col (code s) i = col (code s) j) : False := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
    rw [code_n] at u
    have k := equal_root p (by omega) u
    have h : ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, i < j →
        R5Series.Figure.Affine.num [1,2,4,9,19,35] i ≠ R5Series.Figure.Affine.num [1,2,4,9,19,35] j := by
      decide +kernel
    rw [len,e] at u
    rw [e] at k
    exact h _ (List.mem_range.mpr (l.trans u)) _ (List.mem_range.mpr u) l k
  refine ⟨fun ⦃_ _⦄ m l a _ h => (v m (by omega) a h).elim,?_⟩
  intro x y i m h k u f
  have a := (block (code_order _) (Table.bound h.1.choose_spec)).nonempty
  exact (v (m.trans h.1.left.le) (a.trans_eq u) (Table.bound k.1.choose_spec) f).elim

omit b in
theorem example_paid : ∃ s : Expr, Written s [4,9,19,35] ∧ Live (code s) 3 1 publicRow ∧
    records (code s) 5 ≠ (records (code s) 4).map (moved 3 1) ∧
    (∀ σ, Supply σ (code s) 3 1 4) ∧ Payments s ∧ R5ZFrontYReturn.Retreat s := by
  obtain ⟨s,e,b⟩ := real
  have w : Written s [4,9,19,35] := by
    refine ⟨e,R5ZFrontGate.syntax_iff.mpr ⟨⟨by decide,?_⟩,?_⟩⟩
    · simp only [Outer.Y.good];decide +kernel
    intro m l i
    rw [show Letter.SupportY.scan [4,9,19,35] = [] by decide +kernel] at i
    contradiction
  have n : (code s).n = 6 := by rw [code_n,len,e];rfl
  have diff : records (code s) 5 ≠ (records (code s) 4).map (moved 3 1) := by
    rw [record b 5 (by decide +kernel),record b 4 (by decide +kernel)]
    decide +kernel
  obtain ⟨k,y⟩ := unique_digits e
  have a := relative w.input.first
  have o := code_order s
  have z : (code s) publicRow 2 5 := by rw [b,Cert.bit];decide +kernel
  have pay : ∀ σ, Supply σ (code s) 3 1 4 := fun _ => low_payment (public_end a o (ordered a o k y) z)
    (last b) (by decide) (available_rows b)
  have any ⦃q d g⦄ (l : Live (code s) q d g) : LocalRows (code s) q d := by
    obtain ⟨rfl,rfl⟩ := only b n l
    intro x i j _ _ _
    obtain rfl : x = 4 := by omega
    exact .inr ⟨original,.inl z,pay _⟩
  have p : Payments s := ⟨k,y,fun ⦃_ _ _⦄ l _ _ => any l,fun ⦃_ _ _⦄ l _ _ => .inl (any l)⟩
  exact ⟨_,w,live b,diff,pay,p,retreat w p⟩
end Check
end
end R5ZFrontRetreat
