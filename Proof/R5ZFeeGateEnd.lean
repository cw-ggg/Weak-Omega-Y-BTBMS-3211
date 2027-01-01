import R5ZFeePrivateBarrier
/-! 末位仍在主点树内且在本组达到第一次。空双裸例外不能跨过该末位。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {q d x i u v m f y : ℕ} {g h : Addr}

variable (o : A.Ordered) (p : Issuer A f m h) (b : A ground f x) (a : A (raisedOne m h) m x)
include o p b a

theorem reaches_mirror (t : f < y) (t' : y ≤ x) : mirror f m h ≤ records A y := by
  rcases t'.eq_or_lt with rfl|l
  · exact le_of_not_gt fun u => before_bound p b u a
  by_contra! r
  have d : A ground f y := by
    by_contra n
    obtain ⟨j,g,e,_,w,_⟩ := o l t b n
    exact e.not_ge (before_mirror r w).1
  have e : Direct A f y := ⟨⟨_,d⟩,fun ⦃_⦄ v => (before_mirror r v.choose_spec).1⟩
  have z : SlotMax A y f ground := ⟨d,fun ⦃_⦄ v => (before_mirror r v).2 rfl⟩
  obtain ⟨j,g,k,_,v,u⟩ := o l (p.direct.1.left.trans t) a (before_bound p d r)
  have c := le_antisymm (le_of_not_gt fun t => k.not_ge (p.at_low e z v t)) (ground_le (Table.valid v))
  subst g
  rcases (e.2 ⟨_,v⟩).eq_or_lt with rfl|l
  · exact u b
  exact u ((Table.branch b l le_rfl).mpr ((Table.branch d l le_rfl).mp v))

theorem isolated_short (s : Anchors A) (e : Isolated A f m h) : x < f+2 := by
  by_contra! y
  rcases y.eq_or_lt with rfl|l
  · exact (s.group o p.last.paid.1 p.positive).not_ge
      ((raised_spec p.last.paid.1 p.positive).2.2.1.le.trans (e.old.high a))
  apply e.last
  refine le_antisymm (le_trans ?_ e.copy.le) (reaches_mirror o p b a (by omega) l)
  apply record_before o (by omega : f+1 < f+3)
  intro i g v
  have u := Table.lt v
  by_contra! t
  rcases (by omega : i = f+1 ∨ i = f+2) with rfl|rfl
  · exact e.exit ⟨_,v⟩
  exact e.exit ((show A.BelowCol (f+1) (f+2) from ⟨_,e.body.bit⟩).trans ⟨_,v⟩)

theorem gate_private (s : Anchors A) (n : ¬ pricePlus A f) (last : A.n = x+1) :
    after A f < limit f m h := by
  by_contra nt
  have e := of_not_not (fun t => n ((price_plus p).mpr ⟨nt,t⟩))
  have y := isolated_short o p b a s e
  have z := Table.bound e.body.bit;omega

omit b a o p in
theorem raw_before (t : after A f < limit f m h) (r : rawStop A f m h < A.n) :
    records A (rawStop A f m h) < mirror f m h := by
  obtain ⟨X,k,c⟩ := mirrors_spec t
  have a := after_drop A f (unroll (mirror f m h) (mirrors A f m h)).length
  rw [k,splice,unroll,List.drop_left] at a
  rw [rawStop,Nat.add_right_comm,unroll] at r ⊢
  rw [after_cons r] at a
  exact c.exit _ _ a
end
end R5Z.Fee.Pieces
