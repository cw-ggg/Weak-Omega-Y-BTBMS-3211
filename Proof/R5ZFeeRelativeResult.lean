import R5ZFeeRelativePublic
/-! 无需非公用父许可的原始收费接口，含真实父号、包内旧名和全部公布头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}


def Readable (A : Table) (σ : Atlas) :=
  Scoped A σ ∧
  (∀ ⦃f m h⦄, Issuer A f m h → A publicRow 2 f → after A f < limit f m h →
    let K := quoteBody A (σ.fill A)
    SoundPrice (K f) ∧ K f < Pieces.high (positionOf A m) ∧
    unbillAll (K f) = readBundles A (priceStop A) (σ.fill A) f m h ∧
    ∀ ⦃y⦄, m ∈ pathOf A y → rankPacket (priceCut A y m).idxOf (bill (fromPrice A K f)) = K f) ∧
  (∀ ⦃x i h⦄, A publicRow 2 x → A h i x →
    let M := priceSheet A (quoteBody A (σ.fill A))
    M.settleLow A x h ≤ M.old A x h ∧ (ofLex (M.old A x h)).2 ≤ M.name h.q) ∧
  ∀ ⦃x⦄, A publicRow 2 x → ∀ stop,
    let R := fees σ A
    let D := published R A stop secondRow x
    Named A x x D ∧ privateNames A x D ∧ (rankedFees R A stop x).map (rankSlot (unrank A x)) = D

theorem readable (s : Anchors A) (o : A.Ordered) (k : Returns A) (u : guards A) (a : Anchored σ) :
    Readable A σ := by
  have i := quote_at_source s o k σ
  refine ⟨scope_ok a o s k,?_,fun ⦃_ _ _⦄ => settlement s o k u σ,?_⟩
  · intro f m h p z t
    have c := i p t
    rw [cost,if_pos z] at c
    have y := charged s o k σ p t ((registered s o p).mp z)
    exact ⟨c.1,c.2,y.1,fun ⦃_⦄ r => (y.2 r).trans (quote_at p).symm⟩
  intro x z stop
  have e : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = cost σ A i :=
    fun i w => by rw [cost,if_pos w]
  dsimp only [fees,reading,rankedFees]
  rw [equal_public s o e z]
  have y := siblings s o k u σ
  have names := published_named s o y (empty_ok _ _) z le_rfl stop
  have raw := (i.tables.local_names i.legal).public_names s o y (empty_ok _ _) z le_rfl stop
  have paid : privateNames A x (published (priceBook A (cost σ A)) A stop secondRow x) :=
    fun t h _ v => (raw t h v).1
  exact ⟨names,paid,rendered_back names paid (fun ⦃_⦄ t => unrank_index t)⟩

variable {word : Expr}

theorem internal (h : word.val.take 3 = [1,2,4]) (k : Local (code word) 2) :
    Readable (code word) original :=
  readable (relative h) (code_order _) (returns (relative h) (code_order _) k)
    (internal_guards (relative h) (code_order _) k) (fun _ => rfl)

theorem before_failure (h : word.val.take 3 = [1,2,4]) (w : FirstFrom (code word) 2 q d j)
    (l : 3 ≤ n) (b : n ≤ j+d) : Readable ((code word).take n) original := by
  have a := (relative h).same (take_same _ _).symm l
  have o := (code_order word).take n
  have k := (w.prefix n).mpr b
  exact readable a o (returns a o k) (internal_guards a o k) (fun _ => rfl)

theorem relative_first (h : word.val.take 3 = [1,2,4]) (w : FirstFrom (code word) 2 q d j)
    (t : SlotMax (code word) (q+d) q g) (l : secondRow < g) (v : publicAt (code word) q) :
    Readable ((code word).take (j+d)) original ∧
    (CheckAt (code word) (Pending q d j) → Short (code word) q d j → Readable (code word) original) ∧
    ∃ u v n, ActualTrial word u v q d j g n := by
  have a := relative h
  have o := code_order word
  refine ⟨before_failure h w (by have := w.start;have := w.over.start;omega) le_rfl,
    fun c u => readable a o (first_returns a o w c) (first_guards a o w u) (fun _ => rfl),
    Relative.actual_trial w t l h v⟩
end
end R5Z.Fee.Pieces.Forest.Relative
