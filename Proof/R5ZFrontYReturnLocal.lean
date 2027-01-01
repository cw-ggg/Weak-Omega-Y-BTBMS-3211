import R5ZFrontYReturnFirst

/-! §10.6–7. Separate public trials from the local checks on low or private roots. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
variable {H : Letter.Word} {s a b : Expr} {A B C : Table} {x q d n j : ℕ} {g : Addr}

/-- §10.7. Identity is allowed at the old gate. A cut only needs to preserve
    the shifted raised material, and be monotone in the direction actually used. -/
def Gate (C A B : Table) (q d : ℕ) :=
  ∃ δ : Mixed.Body → Mixed.Body, Monotone δ ∧
    δ (image (left q d) A B q d) = image (left q d) A B q d ∧
    δ (view (right q d) C (q+d)) ≤ image (left q d) C B q d

theorem no_cut (v : view (right q d) C (q+d) ≤ image (left q d) C B q d) : Gate C A B q d :=
  ⟨id,monotone_id,rfl,v⟩

/-- Exact paid views on the original and two actual trial tables. -/
def Bills (C A B : Table) (q d j : ℕ) :=
  (∃ F G, Mixed.Inputs F G C A B q d j) ∧ Gate C A B q d

theorem ranges (w : Written s H) (f : FirstFrom (code s) 2 q d j)
    (p : Live (code s) q d g) (h : secondRow < g) (t : ActualTrial s a b q d j g n)
    (u : Positive.RangeOK (code s) q (q+d)) (v : Positive.RangeOK (code a) q (q+d))
    (r : Positive.RangeOK (code b) (q+d) (j+d)) (z : Positive.RangeOK (code s) (q+d) (j+d))
    (y : (code a) publicRow 2 j) (x0 : (code s) publicRow 2 (j+d))
    (c : Gate (code s) (code a) (code b) q d) : Bills (code s) (code a) (code b) q d j :=
  ⟨⟨_,_,Positive.inputs w.input.first f p.top h t u v r z y x0⟩,c⟩

/-- The trial needs no absolute first failure and no unqualified flatness hypothesis. -/
theorem high_conflict (w : Written s H) (f : FirstFrom (code s) 2 q d j)
    (p : Live (code s) q d g) (h : secondRow < g) (v : publicAt (code s) q)
    (o : TreeOrder (code s))
    (settle : Review s q d j g → ∀ ⦃a b n⦄, ActualTrial s a b q d j g n →
      Bills (code s) (code a) (code b) q d j) : False := by
  have r := review w.input.first f p.top h v (scan_iff.mpr o)
  obtain ⟨a,b,n,t⟩ := Relative.actual_trial f p.top h w.input.first v
  obtain ⟨⟨F,G,i⟩,δ,m,l,u⟩ := settle r t
  exact u.not_gt (Mixed.gate (compressed w.input.first f p.top h t r.2.1 i) δ m l)

/-- Checks for all branches except the delayed first-anchor double-bare entrance.
    The two physical bounds mention only one period of genuine descendants. -/
structure Retreat (s : Expr) : Prop where
  siblings : TreeOrder (code s)
  low : ∀ ⦃q d g⦄, Live (code s) q d g → 2 < q → g ≤ secondRow → Bound (code s) q d
  privateRoot : ∀ ⦃q d g⦄, Live (code s) q d g → secondRow < g → ¬ publicAt (code s) q →
    Bound (code s) q d
  publicRoot : ∀ ⦃q d g⦄, Live (code s) q d g → secondRow < g → publicAt (code s) q →
    Bound (code s) q d ∨ ∀ ⦃j⦄, FirstFrom (code s) 2 q d j → Review s q d j g →
      ∀ ⦃a b n⦄, ActualTrial s a b q d j g n → Bills (code s) (code a) (code b) q d j

theorem reduce_first (w : Written s H) (l : Retreat s) (f : FirstFrom (code s) 2 q d j) :
    q = 2 ∧ Live (code s) 2 d secondRow := by
  obtain ⟨g,p,u⟩ := first_live w l.siblings f
  rcases le_or_gt g secondRow with y|y
  · rcases p.base.eq_or_lt with rfl|k
    · obtain rfl := le_antisymm y (p.top.high p.right)
      exact ⟨rfl,p⟩
    exact (u (l.low p k y)).elim
  by_cases v : publicAt (code s) q
  · exact (high_conflict w f p y v l.siblings (((l.publicRoot p y v).resolve_left u) f)).elim
  exact (u (l.privateRoot p y v)).elim

theorem local_iff (w : Written s H) (l : Retreat s) :
    Local (code s) 2 ↔ ∀ d, Live (code s) 2 d secondRow → ∀ j, ¬ (code s).Over 2 d j := by
  refine ⟨fun h _ _ _ => h le_rfl,fun h => ?_⟩
  by_contra bad
  obtain ⟨q,d,j,f⟩ := choose_iff.mp bad
  obtain ⟨rfl,r⟩ := reduce_first w l f
  exact h _ r j f.over

/-- A passing return always satisfies the one-period subtree check. -/
theorem bound_of_pass (o : A.Ordered) (p : Live A q d g) (u : ∀ j, ¬ A.Over q d j) : Bound A q d := by
  have a : A.BelowCol q (q+d) := ⟨_,p.top.bit⟩
  have l := a.left
  have k := Table.bound p.top.bit
  have b := block o (l.trans k)
  have r := block o k
  have h := ((b.span _).mp a).2
  have y := (Outer.anchor o p.last.eq.symm (by omega) k).mp u
  rw [Bound,physical,physical,← rows_take b.nonempty b.bound,← rows_take r.nonempty r.bound,
    moveWord,List.map_take,List.take_take (l:= (after A q).map _),min_eq_left (by omega)]
  have cut (k : ℕ) (xs : Fee.Word) : xs.take k ≤ xs := by
    induction k generalizing xs with
    | zero => exact le_of_not_gt (List.not_lt_nil _)
    | succ k ih => cases xs with
      | nil => exact le_rfl
      | cons x xs => exact List.cons_le_cons x (ih xs)
  exact take_mono ((cut _ _).trans y.le) d

theorem necessary (h : Local (code s) 2) : Retreat s := by
  have u ⦃q d g⦄ (p : Live (code s) q d g) : Bound (code s) q d :=
    bound_of_pass (code_order _) p fun _ => h p.base
  exact ⟨(closed_iff (code_order _)).mp (fun ⦃_ _ _⦄ l _ _ => h l),
    fun ⦃_ _ _⦄ p _ _ => u p,fun ⦃_ _ _⦄ p _ _ => u p,fun ⦃_ _ _⦄ p _ _ => .inl (u p)⟩

/-- A scan of equal-root siblings and the non-delayed windows is an alternative
    when no compressed public comparison is available. -/
theorem windows (e : scan s.val = true) (h : ∀ ⦃q d g⦄, Live (code s) q d g →
    (2 < q ∨ secondRow < g) → Bound (code s) q d) : Retreat s := by
  refine ⟨scan_iff.mp e,fun ⦃_ _ _⦄ p l _ => h p (.inl l),
    fun ⦃_ _ _⦄ p l _ => h p (.inr l),fun ⦃_ _ _⦄ p l _ => .inl (h p (.inr l))⟩

end R5ZFrontYReturn
