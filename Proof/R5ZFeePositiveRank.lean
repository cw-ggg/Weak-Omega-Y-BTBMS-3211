import R5ZFeePositiveNames
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d i j r m v : ℕ} {h g H b : Addr}
variable {σ : Atlas} {K : ℕ → Invoice}
local notation "T" => priceBook A K
local notation "S" => priceSheet A K
local notation "originalBook" => fees σ A
local notation "cut" => priceStop A
variable (o : A.Ordered) (s : Anchors A) (pr : PriceSource A K) (sib : (priceSheet A K).Siblings A)
  (eq : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = K i)
  (f : FirstFrom A 2 q d j) (z : A publicRow 2 q) (a : A g q (q+d)) (u : secondRow < g)
  (l : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
include o s sib eq f z a u l t n

theorem above (w : PhysicalExit originalBook A q d) (ds : Desc ((originalBook).owed q m H)) :
    PublicExit originalBook A cut q d ∧ face originalBook A q (q+d) = withBare (pureFee 0) (pureFee 0) (publicDue originalBook A cut q (q+d)) := by
  have v := s.active o (.inr z) a u
  have b := (s.supplied o v a u).1
  have c := at_next o b
  have d0 := f.front c
  rw [second_fixed f.start] at d0
  have h := (w.high l t n).same
  have asc : Desc (aboveBare originalBook A (q+d)) := by
    apply paid_desc (trace_exists (A.fits (q+d)) (secondRow < ·) (q+d)).choose_spec
      (fun ⦃_ _⦄ y k => y.trans_le k)
    intro i g p _
    obtain ⟨rfl,rfl⟩ := (returned o f l n).unique p
    rw [←h];exact ds
  have read (x : ℕ) (p : A publicRow 2 x) := bare_real o s sib p (fees σ A)
    (Relative.equal_total s o eq p) (Relative.equal_later s o eq p (Relative.equal_owed s o eq p)
      (ok:=(secondRow < ·)) (fun ⦃_ _⦄ y k => y.trans_le k))
  obtain ⟨_,_,_,p⟩ := read _ z
  obtain ⟨_,_,y,e⟩ := read _ v
  have one := StrongChild.ordinary (R:=originalBook) (price_child A) s o (.inr z) c cut
  have two := StrongChild.ordinary (R:=originalBook) (price_child A) s o (.inr v) d0 cut
  have price : face originalBook A q (q+d) = withBare (pureFee 0) (pureFee 0) (publicDue originalBook A cut q (q+d)) := by
    rw [publicDue,two];exact e.late (y.2 b) asc
  refine ⟨⟨?_,?_,fun no => (no ⟨_,_,l,n⟩).elim⟩,price⟩
  · have k := w.query
    rw [tailAt,e.early (y.2 b),price,p.query] at k
    rw [publicRest,two,one];exact k
  have k := w.needs
  rw [price,p.whole,(bare_strict _ _).lt_iff_lt] at k
  rw [one];exact k

include pr

theorem ranked (w : PhysicalExit originalBook A q d) (ds : Desc ((originalBook).owed q m H)) : RankedHigh originalBook A cut q d := by
  obtain ⟨pu,price⟩ := above o s sib eq f z a u l t n w ds
  obtain ⟨⟨b,D,e,h⟩,same,_⟩ := w.high l t n
  change face originalBook A q (q+d) < credit (reduce (before (originalBook).toSheet A q H)) [b] at h
  rw [price,s.pay_limit o z l,(bare_strict _ _).lt_iff_lt] at h
  have v := s.active o (.inr z) a u
  have k := (s.supplied o v a u).2
  have j0 := unrank_strict A (q+d)
  have p0 : (rankedFees originalBook A cut q).map (rankSlot (unrank A (q+d))) = published originalBook A cut secondRow q := by
    unfold rankedFees fees FeeStar.reading
    rw [Relative.equal_public s o eq z]
    exact unbill o s pr sib z (fun ⦃_⦄ => unrank_prior k) cut
  have p1 : (rankedFees originalBook A cut (q+d)).map (rankSlot (unrank A (q+d))) = published originalBook A cut secondRow (q+d) := by
    unfold rankedFees fees FeeStar.reading
    rw [Relative.equal_public s o eq v]
    exact unbill o s pr sib v (fun ⦃_⦄ => unrank_index) cut
  refine ⟨⟨w,pu,?_⟩,byRank_exit pu j0 (unrank_pos k) p0 p1,?_⟩
  · intro i g p _ _
    obtain ⟨rfl,rfl⟩ := l.unique p
    exact ⟨same,b,D,e,h⟩
  intro i g p _ _
  obtain ⟨rfl,rfl⟩ := l.unique p
  have move : (originalBook).owed q m H = (T).owed q m H := Relative.equal_owed s o eq z l t
  have y := returned o f l n
  have move' : (originalBook).owed (q+d) m H = (T).owed (q+d) m H := Relative.equal_owed s o eq v y t
  constructor
  · apply (list_strict (slot_strict j0)).injective
    rw [move,move',unowed o s pr sib z (τ:=unrank A (q+d)) (fun ⦃_⦄ => unrank_prior k) l t,
      unowed o s pr sib v (τ:=unrank A (q+d)) (fun ⦃_⦄ => unrank_index) y t,←move,←move',same]
  refine ⟨b,D,e,?_⟩
  have lim : aboveLimit (originalBook).toSheet A q H b = aboveLimit S A q H b := by
    unfold aboveLimit fees FeeStar.reading priceBook book
    dsimp only
    rw [Relative.equal_before s o eq (.inl z)]
  have edge := unlimit o s pr sib z (τ:=unrank A (q+d)) (fun ⦃_⦄ => unrank_prior k) l t (move.symm.trans e)
  have w0 := rank_late j0 (positionOf A q) (rankedFees originalBook A cut (q+d))
  rw [unrank_pos k,p1] at w0
  apply (list_strict (letter_strict (packet_strict (γ:=Word) (β:=Word) (ν:=Word) j0))).lt_iff_lt.mp
  rw [lim] at h
  rw [byRankLimit,lim,← byRankLimit,byRankDue,←w0,edge];exact h
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
