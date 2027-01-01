import R5ZFeeMixedFlat
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

variable {σ : Atlas} {w a b : Expr} {F G P : Rule}

theorem taken_iff (t : SlotMax A (q+d) q g) : Taken A q g ↔ ¬ DueOld A q (q+d) := by
  constructor
  · rintro k ⟨m,H,r,n⟩
    exact n (Table.lower t.bit (Table.dest r.paid.1) (k r.paid.1))
  intro n i h y
  obtain ⟨m,H,r,l⟩ := lastPaid y
  exact l.trans (t.high (by by_contra z;exact n ⟨_,_,r,z⟩))

theorem rank_of_order (o : A.Ordered) (s : Anchors A) (f : FirstFrom A 2 q d j)
    (t : SlotMax A (q+d) q g) (l : secondRow < g) (v : publicAt A q)
    (k : TreeOrder A) (domain : Taken A q g ∨ Active.Flat A (q+d)) (σ : Atlas) :
    RankedHigh (fees σ A) A (priceStop A) q d := by
  rcases domain with y|y
  · have u := (closed_iff o).mpr k
    have c := regular s o u
    have h := twin_siblings o (quote_at_source s o c σ).accepted (Boundary.twins s o c u σ)
    exact covered_rank o f t.bit s v l ((taken_iff t).mp y) c σ h
  exact flat_rank o f t.bit y _ s v l _

/-- 给定首败。收费同胞序导出原表检查以及任意对应试写的两侧比较。 -/
theorem joint (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (t : SlotMax (code w) (q+d) q g) (l : secondRow < g) (v : publicAt (code w) q)
    (reg : Register P original (code w)) (ord : Sorted (code w))
    (domain : Taken (code w) q g ∨ Active.Flat (code w) (q+d)) :
    Review w q d j g ∧ (∀ σ, RankedHigh (fees σ (code w)) (code w) (priceStop (code w)) q d) ∧
    ∀ ⦃a b n⦄, ActualTrial w a b q d j g n → ∀ F G,
      Inputs F G (code w) (code a) (code b) q d j → Compared (code w) (code a) (code b) q d j := by
  have h := review_sorted head f t l v reg ord
  exact ⟨h,rank_of_order (code_order _) (relative head) f t l v h.1 domain,
    fun ⦃_ _ _⦄ k _ _ => compressed head f t l k h.2.1⟩

variable {C : Table}

theorem gate (k : Compared C A B q d j) (δ : Body → Body) (m : Monotone δ)
    (still : δ (image (left q d) A B q d) = image (left q d) A B q d) :
    image (left q d) C B q d < δ (view (right q d) C (q+d)) := by
  obtain ⟨r,_,h,_,u,_⟩ := k
  change view (right q d) B (q+d) = image (left q d) A B q d at r
  rw [r] at h
  exact u.trans_le (still.symm.trans_le (m h))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
