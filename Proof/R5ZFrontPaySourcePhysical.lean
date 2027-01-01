import R5ZFrontPaySourcePay
import R5ZCantorLiftFrontierIssue
import R5ZFrontYEntriesRun
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

namespace Run
variable {f : ℕ → Grant} (r : Run A f) (s : Anchors A) (o : A.Ordered)
include r s o

theorem entries {u : Expr} (e : A = code u) (P : Letter.Word → Prop) : R5ZFrontYReturn.Entries u P := by
  subst A
  intro d l a _
  exact (public_lt.not_ge (a.high (r.pub s o l.earlier (Table.bound a.bit)))).elim

/-- Even without a following column, there is a physical reply on an old
    positive row. A following grant cannot reopen it from below. -/
theorem transfer (t : Step A f) (a : LastReturn A q x) (p : PeakLate A q x q publicRow)
    (l : LastPaid A q m H) (k : 0 < H.deg) (σ : Atlas) :
    Route (priceBook A (Relative.cost σ A)) A q x := by
  have y := (s.positive o l.paid.1 k).2.trans_lt (Table.lt l.paid.1)
  have b := Table.bound p.paid.1
  have z := r.pub s o y (a.earlier.trans b)
  apply route s o (r.ord s o) z a p l k σ
  right
  intro h c
  have v := Table.bound c
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := a.earlier;omega : x ≠ 0)
  have u := a.earlier
  obtain ⟨w,j,e⟩ := r.next (by omega) b
  have d := Table.lower j.bit (Table.dest (r.pub s o (by omega : 2 < i) (by omega))) e
  have qi : i = q := le_antisymm (p.paid.2 d) (Nat.lt_succ_iff.mp u)
  subst i
  have old := r.rows y.le b
  cases j0 : f q with
  | own n =>
    have h := ((has (entry q (Table.bare q n))).mp (by rw [old,j0];exact .head _)).bit
    exact ((Addr.tip_left .sky y 0 n).not_ge (p.high le_rfl h)).elim
  | back n =>
    have y0 := t y.le v
    have e' := r.rows (by omega : 2 ≤ q+1) v
    cases j1 : f (q+1) with
    | own _ => rw [j0,j1] at y0;exact False.elim y0
    | back k' =>
      have p' := (has (entry (q+1) publicRow)).mp (by rw [e',j1];cases k' <;> exact .head _)
      have lt := (l.high z).lt_of_ne (fun e => by rw [←e] at k;exact Nat.lt_irrefl _ k)
      exact (p'.top c).trans_lt (Addr.lt_tip (Table.valid z) ((Table.size z).trans (by omega)) lt _)

end Run

open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Port backward)
open R5ZFrontYEntries.Write (readRows read_eq)

/-- Given the actual rendered body, only its emitted grants and the adjacent
    integer checks are used. There is no test on a shifted pair of trees. -/
def body (n : ℕ) (f : ℕ → Grant) := (List.range n).map fun i => (f (i+2)).emit (i+2)

theorem rendered {u : Expr} {H : Weak.Word} {f : ℕ → Grant} (w : Written u H)
    (eq : readRows H = body n f) : Run (code u) f ∧ (code u).n - 3 = n := by
  rw [read_eq w.eq] at eq
  have l := congrArg List.length eq
  rw [after_len,body,List.length_map,List.length_range] at l
  refine ⟨⟨?_⟩,l⟩
  intro i b k
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' b
  have c : (after (code u) 2)[i]'(by rw [after_len];omega) = records (code u) (i+2+1) := by
    simp [after,show 3+i=i+2+1 by omega]
  simp only [eq,body,List.getElem_map,List.getElem_range] at c
  exact c.symm

theorem assembly {u : Expr} {H : Weak.Word} {f : ℕ → Grant} (w : Written u H)
    (eq : readRows H = body n f)
    (dec : ∀ i, 2 ≤ i → i < n+1 → Grant.Falls (f i) (f (i+1))) :
    Run (code u) f ∧ Step (code u) f := by
  obtain ⟨r,l⟩ := rendered w eq
  exact ⟨r,fun ⦃_⦄ h y => dec _ h (by omega)⟩

theorem out {u : Expr} {H : Weak.Word} {f : ℕ → Grant} (w : Written u H)
    (eq : readRows H = body n f)
    (dec : ∀ i, 2 ≤ i → i < n+1 → Grant.Falls (f i) (f (i+1)))
    (p : Port Weak.Word) (q : Port BTBMS.Forest) (x : BTBMS.Forest) :
    Payments u ∧ Frontier.OutY (backward q p) x H := by
  obtain ⟨r,t⟩ := assembly w eq dec
  have a := relative w.input.first
  have o := code_order u
  have k := r.payments a o t rfl
  exact ⟨k,Frontier.paymentsY w (r.entries a o rfl _) k⟩

end R5ZFrontPaySource
