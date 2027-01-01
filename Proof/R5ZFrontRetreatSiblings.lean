import R5ZFrontRetreatLocal

/-! Same-payer groups are selected independently for each pair of equal-root
    trees and each overlapping column. The comparison uses actual tree fees. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open R5Z R5Z.OY R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Tree.Mixed.Positive
open OneY.Normalization (push)
variable {A : Table} {q d x y i : ℕ} {σ : Atlas} {c : ℕ → ℕ}

def Rows (σ : Atlas) (A : Table) (x : ℕ) (c : ℕ → ℕ) : Prop :=
  (ready σ A x ∧ Groups σ A x c (highRows A x)) ∨ c = (fun _ => 0) ∧ LocalZero A x

theorem billed (s : Anchors A) (o : A.Ordered) (a : A publicRow 2 x) (r : Rows σ A x c) :
    BilledAt (fun _ _ => tariff c) σ A x := by
  rcases r with ⟨k,t⟩|⟨rfl,z⟩
  · refine ⟨a,?_⟩
    rw [rankedFees,read_rows s o a k,←rows_parents,←List.map_drop,s.remove o a]
    apply grouped t
    intro b v
    obtain ⟨l,w⟩ := List.mem_filter.mp v
    exact (s.supplied o a (mem_rows.mp l).1 (of_decide_eq_true w)).2
  exact z.billed s o a σ

/-- At equal depth and tag the two sides may use a common local capacity,
    or one of the two-row cases, including the split price. -/
def Pair (A : Table) (x y : ℕ) :=
  A publicRow 2 x ∧ A publicRow 2 y ∧ (Tree.depth A x = Tree.depth A y → publicTag A x = publicTag A y →
    MatchedRows A x y ∨ ∃ c, Rows original A x c ∧ Rows original A y c)

theorem paired (s : Anchors A) (o : A.Ordered) (p : Pair A x y) :
    (stamp A x < stamp A y ↔ leaf original A x < leaf original A y) ∧
    (stamp A x = stamp A y ↔ leaf original A x = leaf original A y) := by
  obtain ⟨a,b,k⟩ := p
  by_cases u : Tree.depth A x = Tree.depth A y ∧ publicTag A x = publicTag A y
  · rcases k u.1 u.2 with m|⟨_,l,r⟩
    · exact matching s o a b (fun _ _ => m) _
    exact ((billed s o a l).encoded s o).order ((billed s o b r).encoded s o)
  exact matching s o a b (fun e f => (u ⟨e,f⟩).elim) _

/-- Stop checking the overlap as soon as one unequal column has been read. -/
def Common (A : Table) (x d : ℕ) := ∀ ⦃i⦄, x ≤ i → i < endpoint A x → i+d < endpoint A (x+d) →
  A.Slide A x d i → Pair A i (i+d)

def Adjacent (A : Table) := ∀ ⦃x d⦄, 2 ≤ x → 0 < d → x+d < A.n → endpoint A x = x+d →
    col A x = col A (x+d) → Common A x d

/- The common-prefix argument specializes R5ZFeePositiveOrder to the actual
   aligned columns, permitting a different partition at every position. -/
theorem rises_at (s : Anchors A) (o : A.Ordered) (p : Common A x d) (z : 2 < x)
    (e : col A x = col A (x+d)) (b : A.BelowCol (x+d) (i+d)) (h : A.Over x d i) :
    tape A (leaf original A) x < tape A (leaf original A) (x+d) := by
  have a := h.start
  have y := ((block o (over_root h).2).span _).mp b
  have m (x : ℕ) : (tape A (leaf original A) x).length = endpoint A x-x := by simp [tape]
  have m0 := m x
  have m1 := m (x+d)
  have j0 (k : ℕ) (u : k < (tape A (leaf original A) x).length) (v : x+k < i) :
      (tape A (leaf original A) x)[k] = (tape A (leaf original A) (x+d))[k]'(by omega) := by
    rw [tape_at,tape_at,show x+d+k=x+k+d by omega]
    have t := p (i:=x+k) (by omega) (by omega) (by omega) (h.prior.restrict v.le)
    have b0 := stamp_move (retain_of_exit h.prior (vacant e)) z v
    rw [push_right (Nat.le_add_right _ _)] at b0
    exact (paired s o t).2.mp b0.symm
  rw [List.lt_iff_exists]
  by_cases u : i < endpoint A x
  · refine .inr ⟨i-x,by omega,by omega,fun k h => j0 k (by omega) (by omega),?_⟩
    rw [tape_at,tape_at,show x+(i-x)=i by omega,show x+d+(i-x)=i+d by omega]
    have t := p a.le u y.2 h.prior
    exact (paired s o t).1.mp (over_stamp s o z e h t.1 t.2.1).2
  refine .inl ⟨?_,by omega⟩
  apply List.ext_getElem (by rw [List.length_take];omega)
  intro k t _
  rw [List.getElem_take];exact j0 k t (by omega)

/-- Equal-root siblings can also be bare or private. Their own attachment test
    precedes the public sibling theorem and cannot assume TreeOrder. -/
def Shorter (A : Table) (x d : ℕ) := endpoint A (x+d) ≤ (x+d)+d ∧
  ∀ ⦃i⦄, x < i → i < x+d → A.BelowCol (x+d) (i+d) → A.Slide A x d i →
    records A (i+d) ≠ (records A i).map (moved x d) →
      Lower A x d i ∨ ∃ σ, EndPrice σ A (i+d) ∧ Supply σ A x d i

def Neighbours (A : Table) := ∀ ⦃x d⦄, 2 ≤ x → 0 < d → x+d < A.n → endpoint A x = x+d →
    col A x = col A (x+d) → Shorter A x d ∨ Common A x d

theorem ordered (s : Anchors A) (o : A.Ordered) (p : Neighbours A) (a : EqualSorted A) : TreeOrder A := by
  obtain ⟨w,rfl⟩ := o.represent
  by_contra c
  obtain ⟨x,d,i,b,u,e,y,h⟩ := adjacent c
  have l := (over_root h).2
  have v := h.width
  rcases p b v l u e with ⟨len,raw⟩|k
  · have bound := (((block o l).span _).mp y).2
    have t : i < x+d := by omega
    have z := ((over_iff o (over_root h).1 v).mp h).2.2.2
    rcases raw h.start t y h.prior z.ne' with w|⟨_,price,funds⟩
    · exact w.strict.not_gt z
    have r := (block o (show x < (code w).n by omega)).span i
    exact clash (r.mpr ⟨h.start,t.trans_eq u.symm⟩) price funds h
  obtain ⟨z,_,_⟩ := k (le_refl x) (by omega) (block o l).nonempty (h.prior.restrict h.start.le)
  obtain ⟨m,r,t⟩ := parts s o z
  have f := ground_direct (names s o z t).1
  have g : OY.Direct (code w) m (x+d) := ground_direct (by rw [←e];exact (names s o z t).1)
  have m0 := f.2 ⟨_,z⟩
  obtain ⟨strict,comp⟩ := a m0 f g u e
  have q := Mixed.compare o (m:=m) (n:=m) ⟨m0,by simpa using g⟩ ⟨m0,by simpa using f⟩ rfl comp
  simp only [Mixed.forest,List.flatMap_singleton] at q
  have lt := rises_at s o k (Table.lt z) e y h
  cases strict
  · exact lt.ne' q
  exact lt.not_gt q

theorem adjacent_order (s : Anchors A) (o : A.Ordered) (p : Adjacent A) (a : EqualSorted A) : TreeOrder A :=
  ordered s o (fun ⦃_ _⦄ l t u w e => .inr (p l t u w e)) a

end R5ZFrontRetreat
