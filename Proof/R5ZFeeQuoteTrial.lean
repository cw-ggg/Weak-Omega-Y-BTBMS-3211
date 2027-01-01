import R5ZFeeEarlyPrice
/-! §10.6 用两份压名原价接星号试写，只在真正发出的未触名私价上比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2550000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f x m i n : ℕ} {H h g l : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {K L : ℕ → Packet γ β ν} {stop stop' : ℕ → ℕ}

def plusUnit (P : Packet γ β ν) : Packet γ β ν := toLex ((ofLex P).1,(ofLex P).2 ++ [⊥])

structure QuoteTrial (A B : Table) (q d : ℕ) (g : Addr) (K L : ℕ → Packet γ β ν)
    (stop stop' : ℕ → ℕ) : Prop where
  left : PriceSource A K
  right : PriceSource B L
  twins : Twins (priceSheet B L) B
  start : ∀ i, q < i → i ≤ q+d → i < stop i
  ends : ∀ i, q ≤ i → i ≤ q+d → stop' (i+d) = stop i+d
  prior : ∀ ⦃i m h⦄, Issuer A i m h → Inside A i q → after A i < limit i m h → L i = K i
  next : ∀ ⦃i m h⦄, Issuer A i m h → q < i → after A i < limit i m h →
    absoluteQuote B L (i+d) (push q d m) = PacketMap.packet q d (absoluteQuote A K i m)
  gate : ∀ ⦃i P t H⦄, g = Addr.tip P q t → Scope B q i (q+d) → i < q+d →
    main B i (P.tip q 0) = some H → ¬ Continued B i H → ¬ pricePlus B (i+d) →
    ¬ pricePlus B i ∧ (∀ ⦃h j⦄, q ≤ j → B h j (q+d) → h ≤ P.tip q 0) ∧
      bill (fromPrice B L (i+d)) = plusUnit (bill (fromPrice B L i))

theorem QuoteTrial.pieces (k : QuoteTrial A B q d g K L stop stop') (w : Window A B q d g)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (s : Anchors A) (o : A.Ordered)
    (p : 2 ≤ q) (e : publicRow ≤ g) :
    PiecesAt A B q d g (pricePlus A) (pricePlus B) (fromPrice A K) (fromPrice B L) stop stop' := by
  refine ⟨k.right.accepted,twin_siblings w.ord k.right.accepted k.twins,
    price_cuts w a b s o p e k.start k.ends,?_,?_,?_⟩
  · intro i l h u v n y
    have t := terminal_issuer u v n
    obtain ⟨c,f⟩ := early_source w o e (y.elim Eq.le (fun h => h.left.le)) t (k.prior t y)
    exact ⟨c,fun _ => ⟨f,k.left.before t y⟩⟩
  · intro i l h u v n y _
    have t := terminal_issuer u v n
    exact k.left.copied k.right w a b (by omega) y t (k.next t y)
  intro i P t H eq y l h n z
  obtain ⟨c,f,v⟩ := k.gate eq y l h n z
  exact ⟨c,f,bill_inj (k.right.legal _) (k.right.legal i).append_unit (v.trans (bill_extra _).symm)⟩
end
end R5Z.Failure.FeeStar
