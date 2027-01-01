import R5ZFeeTreeOriginal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
open OY.Projection
variable {x d : ℕ}

abbrev Amount := OY.Projection.Letter (Packet Word Word Word)

def External (A : Table) (q x : ℕ) (h : Addr) :=
  A.BelowCol q x ∧ h.q ≤ q ∧ h.deg = 0 ∧ ∃ m, LastPaid A x m h

theorem unique (p : External A q x h) (t : External A q x g) : h = g := by
  obtain ⟨_,_,_,_,a⟩ := p
  obtain ⟨_,_,_,_,b⟩ := t
  exact le_antisymm (b.high a.paid.1) (a.high b.paid.1)

def ticket (σ : Atlas) (A : Table) (q x : ℕ) : Amount :=
  if p : ∃ h, External A q x h then (rates σ A).settleLow A x p.choose else pureFee 0

theorem ticket_eq (p : External A q x h) (σ : Atlas) :
    ticket σ A q x = (rates σ A).settleLow A x h := by
  have e : ∃ g, External A q x g := ⟨_,p⟩
  rw [ticket,dif_pos e,unique e.choose_spec p]

theorem bare (p : LastPaid A x m h) (M : Sheet (Packet Word Word Word)) :
    M.issue A x h = pureFee 0 := by
  rw [Sheet.issue]
  cases u : main A x h with
  | none => rfl
  | some g =>
    have v := (main_some.mp u).1
    obtain ⟨H,y,k⟩ := issued_shape v
    have t := p.high v.1.1
    have z : h < g := by
      rcases k with k|k
      · exact y.trans_lt ((Addr.tip_lt _ _ _).trans_eq k.symm)
      exact y.trans_lt ((Addr.tip_right _ _ v.2.1).trans_eq k.symm)
    exact (z.not_ge t).elim

theorem terminal (σ : Atlas) (n : A.n = x+1) (q : ℕ) : ticket σ A q x = pureFee 0 := by
  rw [ticket]
  split
  next e =>
    obtain ⟨_,_,_,m,p⟩ := e.choose_spec
    rw [Sheet.settleLow]
    cases h : cover A e.choose.q x with
    | none => rfl
    | some f =>
      have b : f ≤ x := (cover_some.mp h).2.elim Eq.le (fun y => y.left.le)
      have z : ¬ Inside A f (x+1) := by
        rintro (rfl|a)
        · omega
        have := Table.bound a.choose_spec;omega
      have u : ¬ Direct A e.choose.q (x+1) := by
        intro a;have := Table.bound a.1.choose_spec;omega
      by_cases eq : f = x
      · subst f;simp only [true_or,if_true,bare p]
      simp only [eq,z,u,false_or,if_false]
  rfl

abbrev Piece := Lex (Word × Amount)

def physical (A : Table) (q : ℕ) := rows A (q+1) (endpoint A q)

def tagged (σ : Atlas) (A : Table) (q : ℕ) : Piece :=
  toLex (physical A q,ticket σ A q (endpoint A q - 1))

theorem complete (o : A.Ordered) (b : A.BelowCol q x) (n : A.n = x+1) (σ : Atlas) :
    tagged σ A q = toLex (rows A (q+1) (x+1),pureFee 0) := by
  have r := block o (b.left.trans (Table.bound b.choose_spec))
  have k := r.bound
  have h := ((r.span _).mp b).2
  rw [tagged,physical,show endpoint A q = x+1 by omega,Nat.add_sub_cancel,terminal σ n]
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
