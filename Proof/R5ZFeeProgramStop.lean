import R5ZFeeProgramPlus
/-! §7.2 按 `prepare` 顺序检查同组多次叶、单枚空双裸及有第二副列时的切口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

def programCut (A : Table) (f m : ℕ) (h : Addr) :=
  if priorFull A f m h then f+1 else
  if many A f m h then if A.BelowCol (f+1) (f+2) then f+1 else f+2 else
  if reachesName A f m h then
    if singletonDual A f m then
      if oneCopy A f m h (f+3) ∧ ¬ A.BelowCol (f+3) (f+4) then f+4 else f+3
    else f+1
  else rawStop A f m h

theorem prior_excludes_many (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f)
    (p : Issuer A f m h) (k : priorFull A f m h) : ¬ many A f m h := by
  rintro ⟨g,b,_⟩
  have v := (sub_iff s o p).mp b
  rcases k with ⟨_,t⟩|a|⟨w,n⟩
  · exact turn_no_sub t v
  · exact first_lt.not_ge (v.lowChild.high a)
  exact first_lt.not_ge (v.lowChild.high (mismatch_second s o z p w n))

theorem program_stop (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f) (p : Issuer A f m h) :
    priceStop A f = programCut A f m h := by
  have eq := after_limit A f m h
  rw [← reaches_iff s o z p,← prior_many s o z p] at eq
  have k : reachesName A f m h → ¬ (priorFull A f m h ∨ many A f m h) := fun y a =>
    (prior_many s o z p).mp a |>.ne' ((reaches_iff s o z p).mp y).1
  have big : largeLeaf A f m h ↔ ¬ A.BelowCol (f+1) (f+2) ∧ many A f m h := large_iff s o p
  rw [price_stop p,cutAt,programCut]
  by_cases u : priorFull A f m h
  · have t := prior_excludes_many s o z p u
    have v : ¬ reachesName A f m h := fun e => k e (.inl u)
    simp only [if_pos u,if_neg (eq.mpr (.inl (.inl u))),empty_dual_iff s o p,v,false_and,
      big,t,and_false,if_false]
  rw [if_neg u]
  by_cases w : many A f m h
  · have v : ¬ reachesName A f m h := fun e => k e (.inr w)
    simp only [if_neg (eq.mpr (.inl (.inr w))),empty_dual_iff s o p,v,false_and,
      big,w,and_true,if_false];split_ifs <;> rfl
  rw [if_neg w]
  by_cases y : reachesName A f m h
  · rw [if_pos y,if_neg (eq.mpr (.inr y)),if_neg (mt (fun l => (big.mp l).2) w)]
    simp only [empty_dual_iff s o p,y,true_and,extra_leaf_iff s o p]
  rw [if_neg y,if_pos (of_not_not (mt eq.mp (not_or.mpr ⟨not_or.mpr ⟨u,w⟩,y⟩)))]
end
end R5Z.Fee.Pieces
