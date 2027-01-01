import R5ZFeeRelativeResult
/-! 同列真底树只比到各自出口，出口以后的原料不截表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r L : ℕ} {h g H : Addr}

def TreeOrder (A : Table) := ∀ ⦃x d⦄, 2 ≤ x → 0 < d → x+d < A.n → col A x = col A (x+d) →
    rows A (x+d+1) (endpoint A (x+d)) ≤ run A x d (x+1) (endpoint A x)

def Closed (A : Table) := ∀ ⦃x d i⦄, 2 ≤ x → col A x = col A (x+d) →
    A.BelowCol (x+d) (i+d) → ¬ A.Over x d i

theorem block (o : A.Ordered) (a : x < A.n) : RootRange A (records A x) x (endpoint A x) := by
  have n : ∃ y, x < y ∧ ¬ A.BelowCol x y := ⟨_,a,fun b => lt_irrefl _ (Table.bound b.choose_spec)⟩
  obtain ⟨l,w⟩ := Nat.find_spec n
  have e := Nat.find_min' n (show x < A.n ∧ ¬ A.BelowCol x A.n from
    ⟨a,fun b => lt_irrefl _ (Table.bound b.choose_spec)⟩)
  have h : RootRange A (records A x) x (Nat.find n) := ⟨rfl,l,e,fun t => ⟨fun h =>
    ⟨h.left,lt_of_not_ge fun y => w (interval o (.inr h) l y)⟩,
    fun ⟨a,c⟩ => byContradiction fun f => c.not_ge (Nat.find_min' n ⟨a,f⟩)⟩⟩
  rwa [end_at h]

theorem clear_pair (o : A.Ordered) (a : A.BelowCol (x+d) (i+d))
    (c : rows A (x+d+1) (endpoint A (x+d)) ≤ run A x d (x+1) (endpoint A x)) : ¬ A.Over x d i := by
  intro w
  have b := (over_root w).2
  have g := block o b
  have h := (g.span _).mp a
  obtain ⟨W,k,_⟩ := after_exit o (block o (by omega : x < A.n))
  have y : rows A (x+d+1) (endpoint A (x+d)) ≤ forecast A x d := by
    rw [forecast,k,List.map_append]
    apply c.trans
    change run A x d (x+1) (endpoint A x) ≤ run A x d (x+1) (endpoint A x) ++ moveWord x d W
    generalize run A x d (x+1) (endpoint A x) = U
    clear c
    induction U with
    | nil => exact bot_le
    | cons z U ih => exact consLe.mpr (.inr ⟨rfl,ih⟩)
  rw [← rows_take g.nonempty g.bound] at y
  obtain ⟨u,v,p,z⟩ := (over_iff o (over_root w).1 w.width).mp w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  apply y.not_gt
  have b0 := after_len (A:=A) (p:=x+d)
  have b1 := forecast_len (A:=A) (p:=x) (d:=d)
  rw [List.lt_iff_exists]
  refine .inr ⟨j,by omega,by rw [List.length_take];omega,?_,?_⟩
  · intro i h0
    rw [List.getElem_take,Outer.actual,expected];exact (p _ (by omega) (by omega)).symm
  rw [List.getElem_take,Outer.actual,expected];exact z

theorem closed_iff (o : A.Ordered) : Closed A ↔ TreeOrder A := by
  constructor
  · intro c x d a l b e
    have t : records A x = records A (x+d) := (Outer.sorted _ _).eq_of_mem_iff (Outer.sorted _ _) (by intro a;rw [has,has,e])
    have r := block o b
    rw [← t] at r
    have g := same_return o (by omega : x < x+d) (block o (by omega : x < A.n)) r
    rw [Clear,Nat.add_sub_cancel_left] at g
    exact g fun i k w => c a e ((r.span _).mpr ⟨by have := w.start;omega,k⟩) w
  intro t x d i l e a w
  exact clear_pair o a (t l w.width (over_root w).2 e) w

theorem regular (s : Anchors A) (o : A.Ordered) (c : Closed A) : Returns A := by
  apply Active.to_returns o
  intro x d i p b
  apply c _ (record_same (p.equal o)) b
  cases p with
  | copies a _ => exact (later_root s o a.site).le
  | siblings a b _ _ => exact ((later_root s o a).trans b.1.left).le

def Frontier (A : Table) (X : ℕ) := ∀ ⦃x L⦄, 2 ≤ x → 0 < L → x+L < A.n → col A x = col A (x+L) →
      x+L ≥ X ∨ A.BelowCol (x+L) X →
      rows A (x+L+1) (endpoint A (x+L)) ≤ run A x L (x+1) (endpoint A x)

theorem extend (o : A.Ordered) (w : FirstFrom A 2 q d j) (c : Frontier A (j+d)) : TreeOrder A := by
  intro x L a l b e
  by_cases k : x+L ≥ j+d ∨ A.BelowCol (x+L) (j+d)
  · exact c a l b e k
  have t : records A x = records A (x+L) := (Outer.sorted _ _).eq_of_mem_iff (Outer.sorted _ _) (by intro a;rw [has,has,e])
  have r := block o b
  rw [← t] at r
  have g := same_return o (by omega : x < x+L) (block o (by omega : x < A.n)) r
  rw [Clear,Nat.add_sub_cancel_left] at g
  exact g fun i y u => k (.inr ((r.span _).mpr ⟨lt_of_not_ge (fun z => k (.inl z)),(w.time a u).trans_lt y⟩))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
