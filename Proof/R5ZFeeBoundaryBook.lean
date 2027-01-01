import R5ZFeeBoundaryTwins
/-! 以同列底树序直接控制公用结算。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r L : ℕ} {h g H : Addr}

variable {σ : Atlas}
theorem twins (s : Anchors A) (o : A.Ordered) (c : Returns A) (r : Closed A) (σ : Atlas) :
    Twins (priceSheet A (cost σ A)) A := by
  have k := quote_at_source s o c σ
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
  · obtain ⟨w',q⟩ := private_order o b.paid.1 t v (a.transfer t e)
      ((s.positive o b.paid.1 p).2.trans a.direct.1.left.le) r u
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

theorem readable (s : Anchors A) (o : A.Ordered) (k : Returns A) (u : Closed A) (a : Anchored σ) :
    Readable A σ := by
  have i := quote_at_source s o k σ
  have y := twin_siblings o i.accepted (twins s o k u σ)
  have e : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = cost σ A i :=
    fun i w => by rw [cost,if_pos w]
  refine ⟨scope_ok a o s k,?_,?_,?_⟩
  · intro f m h p z t
    have c := i p t
    rw [cost,if_pos z] at c
    have y := charged s o k σ p t ((registered s o p).mp z)
    exact ⟨c.1,c.2,y.1,fun ⦃_⦄ r => (y.2 r).trans (quote_at p).symm⟩
  · intro x j h z w
    obtain ⟨b,g⟩ := same_rows s o e z w
    dsimp only
    rw [b,g]
    exact ⟨Sheet.settle_le y x h,Sheet.old_limit i.accepted x h⟩
  intro x z stop
  dsimp only [fees,reading,rankedFees]
  rw [equal_public s o e z]
  have names := published_named s o y (empty_ok _ _) z le_rfl stop
  have raw := (i.tables.local_names i.legal).public_names s o y (empty_ok _ _) z le_rfl stop
  have paid : privateNames A x (published (priceBook A (cost σ A)) A stop secondRow x) :=
    fun t h _ v => (raw t h v).1
  exact ⟨names,paid,rendered_back names paid (fun ⦃_⦄ t => unrank_index t)⟩


end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
