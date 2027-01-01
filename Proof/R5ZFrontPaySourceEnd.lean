import R5ZFrontPaySourceTrim
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

/-- Only positions that actually continue above the first grant, or pass an
    unsaturated positive charge to a later low child, can split the reply. -/
def NoTurn (A : Table) (x : ℕ) (H : Addr) :=
  ∀ ⦃g⦄, Band A H x g → ¬ Continued A (x+1) g ∧
    (0 < g.deg → pricePlus A (x+1) ∨ link A x H = none)

variable {K : ℕ → Invoice}
local notation "B" => priceBook A K

theorem no_later (p : LastPaid A x m H) (z : 0 < H.deg) (v : NoTurn A x H)
    (u : (priceSheet A K).Siblings A) {a : Amount} {b : Coin} {D : List Coin}
    (l : ((B).atRow x H).prior < ((B).atRow x H).incoming)
    (r : ((B).atRow x H).incoming ≤ credit ((B).atRow x H).prior [pureFee H.deg])
    (e : debit ((B).atRow x H).prior ((B).atRow x H).incoming = [a]) (f : ¬hit ((B).name x) a)
    (k : ((B).atRow x H).later = b::D) : False := by
  have w := step_read (empty_ok A (priceSheet A K)) (compute _ _ _ x H)
  have h := credit_debit l.le (w.valid p z u).1
  rw [e] at h
  obtain ⟨g,t,c,j,_⟩ := read_forward p z w u f h.symm r k
  cases j with
  | direct _ a _ => exact (v c).1 a
  | low y _ n s _ =>
    rcases (v c).2 n with a|a
    · exact s.1 a
    rw [a] at y;contradiction

theorem retained (u : (priceSheet A K).Siblings A)
    (v : ∀ ⦃x m H⦄, LastPaid A x m H → 0 < H.deg → NoTurn A x H) : Fee.Retained B A := by
  intro x m H p z a b D l r e f k
  exact (no_later p z (v p z) u l r e f k).elim

theorem singleton (p : LastPaid A x m H) (z : 0 < H.deg) (v : NoTurn A x H)
    (u : (priceSheet A K).Siblings A) : ∃ a : Coin, (B).owed x m H = [a] := by
  have k := (step_read (empty_ok A (priceSheet A K)) (compute _ _ _ x H)).valid p z u
  change ((B).atRow x H).valid ((B).name x) H.deg at k
  rw [Receipts.owed,Advance.due,project]
  split
  · exact ⟨_,rfl⟩
  next l =>
    split
    · exact ⟨_,rfl⟩
    next r =>
      cases e : debit ((B).atRow x H).prior ((B).atRow x H).incoming with
      | nil =>
        have f := k.2.1 (lt_of_not_ge l) (le_of_not_gt r)
        rw [e] at f;exact f.elim
      | cons a D =>
        rw [Projection.middle]
        split
        next y =>
          obtain ⟨rfl,f⟩ := y
          cases t : ((B).atRow x H).later with
          | nil => exact ⟨_,rfl⟩
          | cons b D => exact (no_later p z v u (lt_of_not_ge l) (le_of_not_gt r) e f t).elim
        exact ⟨_,rfl⟩

theorem supply (a : Anchors A) (o : A.Ordered) (ord : TreeOrder A)
    (s : A.Slide A q d x) (t : Trim A q d x) (pub : A publicRow 2 (x+d))
    (p : LastPaid A (x+d) m H) (v : 0 < H.deg → NoTurn A (x+d) H) (σ : Atlas) :
    Supply σ A q d x := by
  have u : EndPrice σ A (x+d) := public_end a o ord pub
  rcases Nat.eq_zero_or_pos H.deg with z|z
  · exact single s t u p (by rw [Receipts.final,if_pos z])
  have ec := (closed_iff o).mpr ord
  have rt := regular a o ec
  have sib := twin_siblings o (quote_at_source a o rt σ).accepted (Boundary.twins a o rt ec σ)
  have eq : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = Relative.cost σ A i :=
    fun i h => by rw [Relative.cost,if_pos h]
  obtain ⟨c,w⟩ := singleton p z (v z) sib
  exact single s t u p (a:=c) (by rw [Receipts.final,if_neg z.ne'];exact (Relative.equal_owed a o eq pub p z).trans w)

end R5ZFrontPaySource
