import R5ZFeeRelativeOrder
/-! 公用主点的报价和逆拆。在其它位置用空私段补全接口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}

open Classical

def cost (σ : Atlas) (A : Table) (f : ℕ) : Packet Word Word Word :=
  if A publicRow 2 f then quoteBody A (σ.fill A) f else issueBill []

theorem quote_at_source (s : Anchors A) (o : A.Ordered) (c : Returns A) (σ : Atlas) :
    PriceSource A (cost σ A) := by
  intro f m h p t
  rw [cost]
  split
  next z =>
    refine ⟨?_,quote_limit o p t⟩
    rw [quoteBody,quote_at p]
    exact (bundles s o c σ ((registered s o p).mp z) p t).sound
  exact ⟨(show Bundles (γ:=Word) (β:=Word) (ν:=Word) [] from ⟨.nil,by simp⟩).sound,
    Prod.Lex.lt_iff.mpr (.inl List.Lex.nil)⟩

theorem charged (s : Anchors A) (o : A.Ordered) (c : Returns A) (σ : Atlas)
    (p : Issuer A f m h) (t : after A f < limit f m h) (z : publicAt A m) :
    unbillAll (quoteBody A (σ.fill A) f) = readBundles A (priceStop A) (σ.fill A) f m h ∧
    ∀ ⦃x⦄, m ∈ pathOf A x → rankPacket (priceCut A x m).idxOf
      (bill (fromPrice A (quoteBody A (σ.fill A)) f)) = issueBill (readBundles A (priceStop A) (σ.fill A) f m h) := by
  have r := bundles s o c σ z p t
  constructor
  · rw [quoteBody,quote_at p,r.restore]
  intro x y
  have b := (quote_at_source s o c σ).read p y t
  rw [from_price p,cost,if_pos ((registered s o p).mpr z),quoteBody,quote_at p] at b
  rw [from_price p,quoteBody,quote_at p];exact b

theorem expansion (s : Anchors A) (o : A.Ordered) (c : Returns A) (σ : Atlas)
    (p : Issuer A f m h) (t : after A f < limit f m h) (z : publicAt A m) :
    cells (fromPrice A (cost σ A) f) = (portions A (σ.fill A) f m h).map asCell := by
  have b := bundles s o c σ z p t
  rw [from_price p,if_pos t,cost,if_pos ((registered s o p).mpr z),quoteBody,quote_at p,
    decoded,issueBill,b.ordered.legal.recover,portions,openedBodies,← gather_rank,gather_cells]
  exact List.Pairwise.map _ (fun _ _ v => (bundle_strict (unrank_strict A m)).monotone v) b.between

theorem find_copy (s : Anchors A) (o : A.Ordered) (c : Returns A) (σ : Atlas)
    (p : Issuer A f m h) (t : after A f < limit f m h) (a : i < (mirrors A f m h).length)
    (b : i < (portions A (σ.fill A) f m h).length) :
    ∃ u v, Copy A f m h u v ∧ u = f+1 + width ((mirrors A f m h).take i) ∧
    (mirrors A f m h)[i] = rows A (u+1) v ∧
    (portions A (σ.fill A) f m h)[i] = all A (σ.parts A) m u v := by
  obtain ⟨X,f0,q0⟩ := mirrors_spec t
  obtain ⟨u,v,g,k,w⟩ := actual_range o f0 q0 a
  have l : Copy A f m h u v := ⟨p,t,g ▸ List.getElem_mem _⟩
  refine ⟨u,v,l,k,w,?_⟩
  simp only [portions,openedBodies,readBundles,rawRanges,List.getElem_map,g]
  exact read_all (c.place s o l.site) _ _

theorem matched (s : Anchors A) (o : A.Ordered) (c : Returns A) (σ : Atlas)
    (p : Issuer A f m h) (p' : Issuer A (f+d) m h) (z : publicAt A m)
    (t : after A f < limit f m h) (t' : after A (f+d) < limit (f+d) m h) :
    Matched (mirrors A (f+d) m h) ((mirrors A f m h).map (moveWord f d))
      (cells (fromPrice A (cost σ A) (f+d))) (cells (fromPrice A (cost σ A) f)) := by
  rw [expansion s o c σ p' t' z,expansion s o c σ p t z]
  apply PieceCheck.matched _ (hollow_issued _ _ _ _ _) ((hollow_issued _ _ _ _ _).move _ _)
  intro i a b x y same _ _ e
  obtain ⟨u,v,l,g,k,w⟩ := find_copy s o c σ p' t' a x
  obtain ⟨i,j,h,g',k',w'⟩ := find_copy s o c σ p t (by simpa using b) y
  rw [same,← List.map_take,width_move] at g
  have v0 : u = i+d := by omega
  rw [k,List.getElem_map,k'] at e
  unfold portions at w w'
  rw [k,List.getElem_map,k',w,w']
  exact compare_ranges s o c σ l.site h.site z p.direct.1.left.le (h.first o).le v0 e
end
end R5Z.Fee.Pieces.Forest.Relative
