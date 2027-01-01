import R5ZFeeMixedStamp
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

abbrev Coin := Slot (Packet Word Word Word)
structure Tariff where
  cap : ℕ → ℕ
  price : ℕ → ℕ → Amount
  rise : ∀ r, StrictMono (price r)

/-- 每笔合并 a+1 个同父要求。未达该父容量时须立即退出该父。 -/
inductive Pack (F : Tariff) : List ℕ → List Coin → Prop where
  | nil : Pack F [] []
  | pay {m a : ℕ} {X : List ℕ} {U : List Coin} : a ≤ F.cap m →
      (a < F.cap m → ∀ k ∈ X, k < m) → Pack F X U →
      Pack F (List.replicate (a+1) m ++ X) (mark m (F.price m a) :: U)

variable {F : Tariff} {X Y : List ℕ} {U V : List Coin} {a b : ℕ}

theorem run_short (l : a < b) (k : ∀ i ∈ X, i < m) :
    List.replicate a m ++ X < List.replicate b m ++ Y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append]
      cases X with
      | nil => exact .nil
      | cons i X => exact .rel (k _ List.mem_cons_self)
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [List.replicate_succ,List.replicate_succ (n:=b),List.cons_append,List.cons_append]
      exact .cons (ih (by omega))

theorem Pack.order (p : Pack F X U) (q : Pack F Y V) : (X < Y ↔ U < V) ∧ (X = Y ↔ U = V) := by
  induction p generalizing Y V with
  | nil =>
    cases q with
    | nil => simp
    | pay => simp only [List.replicate_succ,List.cons_append];simp
  | @pay m a X U h k _ ih =>
    cases q with
    | nil => simp only [List.replicate_succ,List.cons_append];simp
    | @pay n b Y V r t p =>
      have first (a b m n : ℕ) (l : m < n) (X Y : List ℕ) :
          List.replicate (a+1) m ++ X < List.replicate (b+1) n ++ Y := by
        rw [List.replicate_succ,List.replicate_succ (n:=b),List.cons_append,List.cons_append]
        exact .rel l
      rcases lt_trichotomy m n with l|rfl|l
      · have u := first a b m n l X Y
        have v : mark m (F.price m a) :: U < mark n (F.price n b) :: V := .rel (Prod.Lex.left _ _ l)
        exact ⟨iff_of_true u v,iff_of_false u.ne v.ne⟩
      case inr.inr =>
        have u := first b a n m l Y X
        have v : mark n (F.price n b) :: V < mark m (F.price m a) :: U := .rel (Prod.Lex.left _ _ l)
        exact ⟨iff_of_false u.not_gt v.not_gt,iff_of_false u.ne' v.ne'⟩
      rcases lt_trichotomy a b with l|rfl|l
      · have u := run_short (Y:=Y) (Nat.succ_lt_succ l) (k (l.trans_le r))
        have v : mark m (F.price m a) :: U < mark m (F.price m b) :: V := .rel (Prod.Lex.right _ (F.rise m l))
        exact ⟨iff_of_true u v,iff_of_false u.ne v.ne⟩
      · have u := ih p
        simp only [List.cons_lt_cons_iff,lt_self_iff_false,true_and,false_or,List.cons.injEq,
          List.append_cancel_left_eq]
        refine ⟨?_,u.2⟩
        induction List.replicate (a+1) m with
        | nil => exact u.1
        | cons i L ih => simp only [List.cons_append,List.cons_lt_cons_iff,lt_self_iff_false,true_and,false_or,ih]
      have u := run_short (Y:=X) (Nat.succ_lt_succ l) (t (l.trans_le h))
      have v : mark m (F.price m b) :: V < mark m (F.price m a) :: U := .rel (Prod.Lex.right _ (F.rise m l))
      exact ⟨iff_of_false u.not_gt v.not_gt,iff_of_false u.ne' v.ne'⟩

def units : Tariff := ⟨fun _ => 0,fun _ => pureFee,fun _ _ _ h => Prod.Lex.left _ _ h⟩

theorem singles (X : List ℕ) : Pack units X (X.map fun m => mark m (pureFee 0)) := by
  induction X with
  | nil => exact .nil
  | cons m X ih => exact Pack.pay (m:=m) (a:=0) le_rfl (fun h => (Nat.lt_irrefl 0 h).elim) ih
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
