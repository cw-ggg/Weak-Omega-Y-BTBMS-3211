import R5ZFeeMixedHidden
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

variable {F : Rule} {σ τ : Atlas}

def clear (A : Table) (q i : ℕ) := ∀ f, q ≤ f → f < i → A.BelowCol f i → priceStop A f ≤ i

def shown (A : Table) (q i : ℕ) := A.BelowCol q i ∧ A publicRow 2 i ∧ ¬ hidden A q i ∧ clear A q i

theorem visible_iff (o : A.Ordered) (b : A.BelowCol q i) :
    shown A q i ↔ A publicRow 2 i ∧ ¬ omitAt A i ∧ clear A q i := by
  constructor
  · exact fun t => ⟨t.2.1,fun h => t.2.2.1 ⟨i,b.left,.inl rfl,h⟩,t.2.2.2⟩
  rintro ⟨z,v,w⟩
  refine ⟨b,z,?_,w⟩
  rintro ⟨f,l,y,t⟩
  rcases y with rfl|y
  · exact v t
  have u := y.left.trans (Table.bound b.choose_spec)
  exact (((block o u).span _).mp y).2.not_ge (((spent_end o u).mp t.1).2.trans (w f l.le y.left y))

def shownTo (A : Table) (q n : ℕ) := (List.range n).filter fun i => decide (shown A q i)

def seen (A : Table) (q : ℕ) := shownTo A q A.n

theorem mem_seen : i ∈ seen A q ↔ shown A q i := by
  rw [seen,shownTo,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => Table.bound h.1.choose_spec

abbrev Body := Lex (List Leaf × Amount)

def endFee (σ : Atlas) (A : Table) (q : ℕ) := ticket σ A q (endpoint A q - 1)

def view (σ : Atlas) (A : Table) (q : ℕ) : Body := toLex ((seen A q).map (leaf σ A),endFee σ A q)

theorem end_min (o : A.Ordered) (b : A.BelowCol q x) (n : A.n = x+1) (σ : Atlas) :
    endFee σ A q = pureFee 0 := by
  exact congrArg (fun t : Piece => (ofLex t).2) (complete o b n σ)

theorem path_before_cut (b : x < A.n) : ∃ T, seen A q = shownTo A q x ++
    ((if shown A q x then [x] else []) ++ T) ∧ (A.n = x+1 → T = []) := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le b
  refine ⟨((List.range n).map fun t => x+1+t).filter fun i => decide (shown A q i),?_,?_⟩
  · unfold seen shownTo
    change A.n = x+1+n at e
    rw [e,List.range_add,List.range_succ,List.filter_append,List.filter_append,List.append_assoc]
    split <;> simp_all only [List.filter_cons,List.filter_nil,decide_eq_true_eq,ite_true,ite_false]
  intro t
  rw [show n = 0 by omega];rfl

theorem same_stamp (e : A.Same B n) (l : i < n) : stamp A i = stamp B i := by
  have y : parents A i = parents B i := parents_eq (by
    have u := parents_spec B i;rw [←e.colEq l] at u;exact u)
  rw [stamp,stamp,depth_same e l,←y]
  congr 2
  apply List.map_congr_left
  intro k u
  exact congrArg List.length (same_path e ((ancestor (List.mem_of_mem_drop u)).left.trans l))

/-- 各位置独立核对可见性与实收分组，保留原表末尾的定价。 -/
structure LedgerAt (F : Rule) (σ : Atlas) (A : Table) (q x : ℕ) : Prop where
  due : ∀ ⦃i⦄, i ≤ x → shown A q i → BilledAt F σ A i

structure Check (F : Rule) (σ τ : Atlas) (A B : Table) (q x : ℕ) : Prop where
  left : LedgerAt F σ A q x
  right : LedgerAt F τ B q x
  keep : ∀ ⦃i⦄, i < x → (shown A q i ↔ shown B q i)

variable (s : Anchors A) (o : A.Ordered) (t : Anchors B) (p : B.Ordered)
  (e : A.Same B x) (c : Check F σ τ A B q x)
include s o t p e c

theorem common : (shownTo A q x).map (leaf σ A) = (shownTo B q x).map (leaf τ B) := by
  have eq : shownTo A q x = shownTo B q x := by
    apply List.filter_congr
    intro i k
    exact decide_eq_decide.mpr (c.keep (List.mem_range.mp k))
  rw [←eq]
  apply List.map_congr_left
  intro i k
  obtain ⟨a,b⟩ := List.mem_filter.mp k
  have l := List.mem_range.mp a
  have y := of_decide_eq_true b
  exact (((c.left.due l.le y).encoded s o).order
    ((c.right.due l.le ((c.keep l).mp y)).encoded t p)).2.mp (same_stamp e l)

theorem first_diff (a : shown A q x) (b : shown B q x) (l : records A x < records B x) :
    view σ A q < view τ B q := by
  have k : Earlier (col A x) (col B x) x := by
    rcases e.tri with u|u|u
    · exact u
    · exact (l.ne (record_eq u)).elim
    exact (l.not_gt (record_lt e.symm u)).elim
  have v := stamp_lt s o a.2.1 t p b.2.1 e (parents_lt e k)
  have y := (((c.left.due le_rfl a).encoded s o).order ((c.right.due le_rfl b).encoded t p)).1.mp v
  obtain ⟨X,h,_⟩ := path_before_cut (q:=q) (Table.bound a.1.choose_spec)
  obtain ⟨Y,g,_⟩ := path_before_cut (q:=q) (Table.bound b.1.choose_spec)
  rw [view,view,h,g,if_pos a,if_pos b]
  simp only [List.map_append,List.cons_append,List.nil_append,common s o t p e c]
  exact Prod.Lex.left _ _ (List.Lex.append_left _ (.rel y) _)

theorem last_le (a : shown A q x) (b : shown B q x) (l : records A x ≤ records B x)
    (n : A.n = x+1) : view σ A q ≤ view τ B q := by
  rcases l.lt_or_eq with u|u
  · exact (first_diff s o t p e c a b u).le
  have eq : Agree (col A x) (col B x) x := by
    rcases e.tri with z|z|z
    · exact (u.not_lt (record_lt e z)).elim
    · exact z
    exact (u.not_gt (record_lt e.symm z)).elim
  have v := e.column eq
  have y := (((c.left.due le_rfl a).encoded s o).order ((c.right.due le_rfl b).encoded t p)).2.mp
    (same_stamp v (Nat.lt_succ_self _))
  obtain ⟨X,h,u⟩ := path_before_cut (q:=q) (Table.bound a.1.choose_spec)
  obtain ⟨Y,g,_⟩ := path_before_cut (q:=q) (Table.bound b.1.choose_spec)
  rw [view,view,h,g,u n,if_pos a,if_pos b,end_min o a.1 n]
  simp only [List.map_append,List.map_singleton,List.cons_append,List.nil_append,
    common s o t p e c,y]
  cases Y with
  | nil => exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,pure_min _⟩)
  | cons i Y => exact le_of_lt (Prod.Lex.left _ _ (List.Lex.append_left _ (.cons .nil) _))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
