import R5ZFeeStarRoot
/-! 在同一底树上滤去已收下的整棵。隐藏项在末高结算以后才跳过。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee OmegaY.Normalization.Scale Table Classical
open OneY.Normalization (push)
variable {A B : Table} {x q d i j m n : ℕ} {g h H P : Addr}
  {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
  {stop stop' : ℕ → ℕ} {plus plus' : ℕ → Prop}
local notation "μ" => push q d

/-- 在相同私段末界上检查两处，终点允许等于整片长度。 -/
structure Cuts (q d : ℕ) (plus plus' : ℕ → Prop) (stop stop' : ℕ → ℕ) : Prop where
  after : ∀ i, q < i → i ≤ q+d → i < stop i
  sat : ∀ i, q < i → i ≤ q+d → (plus' (i+d) ↔ plus i)
  ends : ∀ i, q ≤ i → i ≤ q+d → stop' (i+d) = stop i+d

def Omitted (A : Table) (plus : ℕ → Prop) (stop : ℕ → ℕ) (x : ℕ) :=
  Spent A plus stop x ∧ (Borrow A x ∨ ∃ i, Collected A stop i x)

def Skipped (A : Table) (q : ℕ) (plus : ℕ → Prop) (stop : ℕ → ℕ) (x : ℕ) :=
  ∃ j, q < j ∧ Inside A j x ∧ Omitted A plus stop j

def visible (R : Receipts α) (A : Table) (q : ℕ) (stop : ℕ → ℕ) :=
  ((sites A q A.n).filter fun i => decide (¬ Skipped A q R.plus stop i)).map (total R A)

namespace Window
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
include w a b

theorem point (u : q < x) (l : x ≤ q+d) : CopyAt A B q d x := by
  have s := w.slide
  rw [← a] at s
  exact (body_copy s rfl (by omega)).2 _ (mem_sites.mpr ⟨by omega,
    (below_shift s u (by omega)).mp (w.site u l)⟩)

theorem omitted_eq (k : Cuts q d plus plus' stop stop') (u : q < x) (l : x ≤ q+d) :
    Omitted B plus' stop' (x+d) ↔ Omitted A plus stop x := by
  have c := w.point a b u l
  rw [Omitted,Omitted,spent_move w.slide a (by omega) u (k.after _ u l) (k.sat _ u l) (k.ends _ u.le l)]
  apply and_congr_right
  intro _
  apply or_congr
  · rcases (Nat.succ_le_of_lt u).eq_or_lt with rfl|t
    · have y := c.moved
      rw [show q+1+d=q+d+1 by omega] at y ⊢
      exact iff_of_false (no_first_loan y) (no_first_loan c.root)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    exact borrow_move w.slide (by omega) (w.point a b (by omega) (by omega)) c
  have eq : ∀ i, q ≤ i → i < x → (Collected B stop' (i+d) (x+d) ↔ Collected A stop i x) := by
    intro i r t
    rcases r.eq_or_lt with rfl|r
    · exact w.root_move u l (k.ends _ le_rfl (by omega))
    exact inner_move w.slide (by omega) r t (w.point a b r (by omega)) (k.ends _ r.le (by omega))
  constructor
  · rintro ⟨j,e⟩
    have ⟨_,_,_,_,_,o⟩ := e
    have z := o.1.2 c.moved
    have y := o.1.1.left
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    exact ⟨i,(eq i (by omega) (by omega)).mp e⟩
  rintro ⟨i,e⟩
  have ⟨_,_,_,_,_,o⟩ := e
  exact ⟨_,(eq _ (o.1.2 c.root) o.1.1.left).mpr e⟩

theorem skipped_eq (k : Cuts q d plus plus' stop stop') (u : q < x) (l : x ≤ q+d) :
    Skipped B (q+d) plus' stop' (x+d) ↔ Skipped A q plus stop x := by
  have y (j : ℕ) (t : q < j) : Inside B (j+d) (x+d) ↔ Inside A j x := by
    have e := below w.slide (Nat.lt_succ_of_le l) u j
    rw [push_right t.le] at e
    rw [Inside,Inside,e,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨i,t,v,e⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
    have z := (y j (by omega)).mp v
    have r : j ≤ x := z.elim Eq.le (fun b => b.left.le)
    exact ⟨j,by omega,z,(w.omitted_eq a b k (by omega) (r.trans l)).mp e⟩
  rintro ⟨i,t,v,e⟩
  have r : i ≤ x := v.elim Eq.le (fun b => b.left.le)
  exact ⟨i+d,by omega,(y _ t).mpr v,(w.omitted_eq a b k t (r.trans l)).mpr e⟩
end Window

theorem Pricing.visible_eq (p : Pricing A B q d g R T f read) {gate gate' : ℕ → Addr}
    (left : Ordinary R A q gate) (right : Ordinary T B (q+d) gate')
    (moveGate : ∀ x, q < x → x ≤ q+d → gate' (x+d) = (gate x).map (μ))
    (k : Cuts q d R.plus T.plus stop stop') :
    visible T B (q+d) stop' = (visible R A q stop).map (List.map (shift q d f)) := by
  have a := p.width
  have b := p.width'
  have s := p.copy.slide
  rw [← a] at s
  have e : B.n = A.n+d := by omega
  rw [visible,visible,e,sites_shift s,List.filter_map,List.map_map,List.map_map]
  have filter : ((sites A q A.n).filter ((fun j => decide (¬Skipped B (q+d) T.plus stop' j)) ∘ (· + d))) =
      ((sites A q A.n).filter (fun j => decide (¬Skipped A q R.plus stop j))) := by
    apply List.filter_congr
    intro j y
    obtain ⟨t,v⟩ := mem_sites.mp y
    simp only [Function.comp_apply,p.copy.skipped_eq a b k v.left (by omega)]
  rw [filter]
  apply List.map_congr_left
  intro i t
  have y := (List.mem_filter.mp t).1
  obtain ⟨u,w⟩ := mem_sites.mp y
  exact (p.inputs left right moveGate y).receipt p.localFee.rename p.copy
    (p.copy.point a b w.left (by omega)) (by omega) p.accept p.order
end R5Z.Failure.FeeStar
