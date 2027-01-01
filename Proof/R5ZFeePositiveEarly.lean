import R5ZFeePositiveJoint
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
namespace Sample
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
variable {p : Bool}

theorem at3 (s : Anchors A) (o : A.Ordered) (k : A.bit = Cert.bit (grid p)) :
    shown A 2 3 ∧ shownTo A 2 3 = [] := by
  obtain ⟨_,w⟩ := source3 k
  have a : OpenAt A 2 3 := by
    intro i m h u l c
    have t := (s.positive o c.last.paid.1 c.positive).2
    have y := Table.lt c.last.paid.1
    obtain rfl : i = 3 := by omega
    exact w
  refine ⟨(visible o a le_rfl).mpr ⟨⟨_,pub k⟩,pub k⟩,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  intro i v
  obtain ⟨l,t⟩ := List.mem_filter.mp v
  exact (List.mem_range.mp l).not_ge (of_decide_eq_true t).1.left

theorem exposes (s : Anchors A) (o : A.Ordered) (t : Anchors B) (y : B.Ordered)
    (k : A.bit = Cert.bit (grid false)) (v : B.bit = Cert.bit (grid true)) (σ τ : Atlas) :
    A.Same B 4 ∧ records A 4 < records B 4 ∧ stamp A 3 = stamp B 3 ∧
    rankedFees (fees σ A) A (priceStop A) 3 < rankedFees (fees τ B) B (priceStop B) 3 ∧
    leaf σ A 3 < leaf τ B 3 ∧ view σ A 2 < view τ B 2 := by
  have e : A.Same B 4 := by
    intro _ _ j h
    rw [k,v];rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl
  have a : records A 4 < records B 4 := by
    rw [Cert.record k 4 (by decide +kernel),Cert.record v 4 (by decide +kernel)];decide +kernel
  have c : rankedFees (fees σ A) A (priceStop A) 3 < rankedFees (fees τ B) B (priceStop B) 3 := by
    obtain ⟨i,u⟩ := source3 k
    obtain ⟨j,w⟩ := source3 v
    have d2 : positionOf A 2 = positionOf B 2 := congrArg List.length (same_path e (by decide : 2 < 4))
    rw [pair_low s o (pub k) i u σ rfl rfl (top k) (by decide +kernel)
      ⟨2,highRow,by decide +kernel,by rw [k,Cert.bit];decide +kernel⟩,
      pair_high t y (pub v) j w τ rfl rfl (h:=Cert.single 3 0) (by decide +kernel)
        (by rw [v,Cert.bit];decide +kernel),d2]
    exact .rel (Prod.Lex.right _ (private_lt (by decide : 0 < 1) _))
  have l : leaf σ A 3 < leaf τ B 3 := by
    have d3 : publicTag A 3 = publicTag B 3 := by rw [publicTag,publicTag,positionOf,positionOf,same_path e (by decide : 3 < 4)]
    rw [leaf,leaf,depth_same e (by decide : 3 < 4),publicHead,publicHead,d3]
    exact Prod.Lex.right _ (Prod.Lex.right _ c)
  refine ⟨e,a,same_stamp e (by decide),c,l,?_⟩
  obtain ⟨r,g⟩ := at3 s o k
  obtain ⟨w,b0⟩ := at3 t y v
  obtain ⟨_,a0,_⟩ := path_before_cut (q:=2) (Table.bound (pub k))
  obtain ⟨_,a1,_⟩ := path_before_cut (q:=2) (Table.bound (pub v))
  rw [view,view,a0,a1,g,b0,if_pos r,if_pos w]
  simp only [List.nil_append,List.cons_append,List.map_cons]
  exact Prod.Lex.left _ _ (List.Lex.rel l)
end Sample
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
