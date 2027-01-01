import R5ZFeeRelativeQuote
/-! 原域同胞价界以及退出时的实际借价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}

open Classical

def guards (A : Table) := ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) →
    col A f = col A (f+d) → after A f < limit f m h → BeforeExit A f m d h

theorem internal_guards (s : Anchors A) (o : A.Ordered) (k : Local A 2) : guards A := by
  intro f m d h p _ _ _ _ _ _
  exact k ((s.positive o p.last.paid.1 p.positive).2.trans p.direct.1.left.le)

theorem first_guards (s : Anchors A) (o : A.Ordered) (p : FirstFrom A 2 q d j)
    (k : Short A q d j) : guards A := by
  intro f m d h a b t w y i l u
  exact k.twins a b t w y i l (p.pending
    ((s.positive o a.last.paid.1 a.positive).2.trans a.direct.1.left.le) u) u

theorem siblings (s : Anchors A) (o : A.Ordered) (c : Returns A) (r : guards A) (σ : Atlas) :
    (priceSheet A (cost σ A)).Siblings A := by
  have k := quote_at_source s o c σ
  apply twin_siblings o k.accepted
  intro m f u h d e l t b p n
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have v : 0 < g := by omega
  have a : Issuer A f m h := ⟨d,b,p⟩
  have w := k.individual a
  have y := k.individual (a.transfer t e)
  let z := fromPrice A (cost σ A)
  change (pricePlus A (f+g) → Pieces.high m ≤ bill (z f)) ∧
    (¬ pricePlus A (f+g) → bill (z (f+g)) ≤ bill (z f))
  by_cases u : after A f < limit f m h
  · obtain ⟨w',q⟩ := before_exit o b.paid.1 t v (r a v e t u) u
    refine ⟨fun h' => ((y.openPrice w').1 h').elim,fun _ => ?_⟩
    by_cases pub : publicAt A m
    · have j := (matched s o c σ a (a.transfer t e) pub u w').prices (k.legal _) q
      exact j.elim le_of_lt (fun z => z.1.le)
    have b1 := mt (registered s o a).mp pub
    have b2 := mt (registered s o (a.transfer t e)).mp pub
    unfold z
    rw [from_price a,from_price (a.transfer t e),if_pos u,if_pos w',cost,cost,if_neg b1,if_neg b2]
  unfold z
  rw [w.exceptional u n,at_name]
  refine ⟨fun _ => le_rfl,fun p => ?_⟩
  rcases y.max p with t|t
  · exact (lt_of_not_ge (mt touches.mp t)).le
  rw [t,at_name]

variable {K J : ℕ → Packet Word Word Word}

theorem same_issue (s : Anchors A) (o : A.Ordered) (e : ∀ i, A publicRow 2 i → K i = J i)
    (l : 2 ≤ h.q → publicAt A h.q) (f : ℕ) : (priceSheet A K).issue A f h = (priceSheet A J).issue A f h := by
  rw [Sheet.issue,Sheet.issue]
  cases t : main A f h with
  | none => rfl
  | some g =>
    have a := (main_some.mp t).1
    have z := s.active o (l (s.positive o a.1.1 a.2.1).2) a.1.1 (s.positive o a.1.1 a.2.1).1
    simp only [priceSheet,sheet,fromPrice,e f z]
    rfl

theorem row_root (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) (a : A h i x)
    (l : 2 ≤ h.q) : publicAt A h.q := by
  have w := Table.root a
  rcases l.eq_or_lt with p|p
  · exact .inl p.symm
  by_cases b : secondRow < h
  · exact public_in_path (s.supplied o z w b).2
  have u := le_of_not_gt b
  have y := Table.valid a
  have e := ground_le y
  rcases e.eq_or_lt with rfl|e
  · exact (Nat.not_lt_zero _ p).elim
  have v := le_antisymm u (s.second_floor o w e)
  subst h
  exact (show ¬ 2 < 1 by decide) p |>.elim

theorem same_rows (s : Anchors A) (o : A.Ordered) (e : ∀ i, A publicRow 2 i → K i = J i)
    (z : A publicRow 2 x) (a : A h i x) :
    (priceSheet A K).old A x h = (priceSheet A J).old A x h ∧
    (priceSheet A K).settleLow A x h = (priceSheet A J).settleLow A x h := by
  have w := same_issue s o e (row_root s o z a)
  simp only [Sheet.old,Sheet.settleLow]
  cases cover A h.q x with
  | none => exact ⟨rfl,rfl⟩
  | some f => simp only [w,and_self]

/-- 原报价在公用实格上的末低行不超过原价，包括换到下一棵树的借价。 -/
theorem settlement (s : Anchors A) (o : A.Ordered) (c : Returns A) (r : guards A) (σ : Atlas)
    (z : A publicRow 2 x) (a : A h i x) :
    let M := priceSheet A (quoteBody A (σ.fill A))
    M.settleLow A x h ≤ M.old A x h ∧ (ofLex (M.old A x h)).2 ≤ M.name h.q := by
  have e : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = cost σ A i :=
    fun i w => by rw [cost,if_pos w]
  obtain ⟨b,g⟩ := same_rows s o e z a
  dsimp only
  rw [b,g]
  exact ⟨Sheet.settle_le (siblings s o c r σ) x h,Sheet.old_limit (quote_at_source s o c σ).accepted x h⟩
end
end R5Z.Fee.Pieces.Forest.Relative
