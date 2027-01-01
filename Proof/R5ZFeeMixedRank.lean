import R5ZFeeMixedCovered
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d i j r m : ℕ} {h g : Addr}

abbrev Invoice := Packet Word Word Word
variable {K J : ℕ → Invoice}

theorem first_total (s : Anchors A) (o : A.Ordered) (b : A secondRow 2 3) (R T : Receipts Invoice) :
    total R A 2 = total T A 2 := by
  have f : Active.Flat A 2 := by
    intro y i h l e
    rcases s.early o e ((Table.lt e).trans_le l) with rfl|rfl <;> rfl
  obtain ⟨_,_,p,_⟩ := lastPaid s.second.bit
  have u (M : Receipts Invoice) := f.end_plain M p (Table.lt p.paid.1) (.inl rfl) (.inr ⟨_,b⟩)
  rw [(u R).whole,(u T).whole]

theorem zero_pub (s : Anchors A) (o : A.Ordered) (b : A secondRow 2 3) (K : ℕ → Invoice) :
    published (priceBook A K) A (priceStop A) secondRow 2 = [] := by
  rw [StrongChild.ordinary (R:=priceBook A K) (price_child A) s o (.inl rfl) b,s.noBare o]

variable (o : A.Ordered) (f : FirstFrom A 2 q d j) (a : A g q (q+d))
  (s : Anchors A) (pub : publicAt A q) (hi : secondRow < g) (n : ¬ DueOld A q (q+d))
  (rt : Returns A) (σ : Atlas) (gu : (priceSheet A (Relative.cost σ A)).Siblings A)
include o f a s pub hi n rt gu

local notation "R" => fees σ A
local notation "T" => priceBook A (Relative.cost σ A)
local notation "cut" => priceStop A

theorem covered_rank : RankedHigh R A cut q d := by
  have y := gu
  obtain ⟨u,v⟩ := covered o f a s pub hi y (empty_ok _ _) (price_child A) n
  have z := s.active o pub a hi
  have e := (s.supplied o z a hi).2
  have b := at_next o (s.supplied o z a hi).1
  have eq : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = Relative.cost σ A i :=
    fun i w => by rw [Relative.cost,if_pos w]
  have tq : total R A q = total T A q := by
    rcases pub with rfl|p
    · exact first_total s o b _ _
    exact Relative.equal_total s o eq p
  have tz : total R A (q+d) = total T A (q+d) := Relative.equal_total s o eq z
  have pq : published R A cut secondRow q = published T A cut secondRow q := by
    rcases pub with rfl|p
    · exact (zero_pub s o b _).trans (zero_pub s o b _).symm
    exact Relative.equal_public s o eq p _ _
  have pz : published R A cut secondRow (q+d) = published T A cut secondRow (q+d) :=
    Relative.equal_public s o eq z _ _
  have ph : PhysicalExit R A q d := by
    constructor
    · rw [tailAt,face,tq,tz];exact u.query
    · rw [face,tq,tz];exact u.needs
    · rw [tailAt,tz];exact u.closed
    exact fun ⦃_ _⦄ r _ t => (n ⟨_,_,r,t⟩).elim
  have pu : PublicExit R A cut q d := by
    constructor
    · rw [publicRest,publicDue,pq,pz];exact v.query
    · rw [publicDue,pq,pz];exact v.needs
    rw [publicRest,pz];exact v.closed
  have names0 := quote_at_source s o rt σ
  have un (x : ℕ) (h : A publicRow 2 x) (τ : ℕ → ℕ) (k : ∀ ⦃i⦄, i ∈ pathOf A x → τ ((pathOf A x).idxOf i) = i) :
      (rankedFees R A cut x).map (rankSlot τ) = published R A cut secondRow x := by
    have a0 := published_named s o y (empty_ok _ _) h le_rfl cut
    have v0 := (names0.tables.local_names names0.legal).public_names s o y (empty_ok _ _) h le_rfl cut
    have a1 : published R A cut secondRow x = published T A cut secondRow x := Relative.equal_public s o eq h _ _
    rw [rankedFees,a1]
    exact rendered_back a0 (fun t w _ p => (v0 t w p).1) k
  refine ⟨⟨ph,pu,fun ⦃_ _⦄ r _ t => (n ⟨_,_,r,t⟩).elim⟩,?_,fun ⦃_ _⦄ r _ t => (n ⟨_,_,r,t⟩).elim⟩
  apply byRank_exit pu (unrank_strict A (q+d)) (unrank_pos e)
  · rcases pub with rfl|p
    · rw [rankedFees,pq,zero_pub s o b];rfl
    exact un q p _ (fun ⦃_⦄ => unrank_prior e)
  exact un _ z _ (fun ⦃_⦄ => unrank_index)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
