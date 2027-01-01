import R5ZFeeReplicate
/-! §7.2 由副列、空双裸后继和同组多次终止判定实际前进到哪一列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B : Table} {x y i j n q d f m r : ℕ} {g h H : Addr}

structure EmptyDual (A : Table) (f m : ℕ) (h : Addr) : Prop where
  copy : records A (f+1) = mirror f m h
  body : SlotMax A (f+2) (f+1) ground
  old : SlotMax A (f+2) m secondRow
  dual : SlotMax A (f+2) 2 secondRow
  exit : ¬ A.BelowCol (f+1) (f+3)

theorem isolated_iff : Isolated A f m h ↔ EmptyDual A f m h ∧ records A (f+3) ≠ mirror f m h :=
  ⟨fun u => ⟨⟨u.copy,u.body,u.old,u.dual,u.exit⟩,u.last⟩,fun ⟨u,t⟩ => ⟨u.copy,u.body,u.old,u.dual,u.exit,t⟩⟩

def extraLeaf (A : Table) (f m : ℕ) (h : Addr) :=
  records A (f+3) = mirror f m h ∧ ¬ A.BelowCol (f+3) (f+4)

def largeLeaf (A : Table) (f m : ℕ) (h : Addr) := SlotMax A (f+1) f ground ∧ ¬ A.BelowCol (f+1) (f+2) ∧
    ∃ g, SlotMax A (f+1) m g ∧ low g m = low h m ∧ 1 < g.deg ∧ ¬ Continued A (f+1) g

def cutAt (A : Table) (f m : ℕ) (h : Addr) :=
  if after A f < limit f m h then rawStop A f m h else
  if EmptyDual A f m h then if extraLeaf A f m h then f+4 else f+3 else
  if largeLeaf A f m h then f+2 else f+1

def priceStop (A : Table) (f : ℕ) :=
  match principal A f with
  | none => f+1
  | some (m,h) => cutAt A f m h

theorem price_stop (p : Issuer A f m h) : priceStop A f = cutAt A f m h := by
  rw [priceStop,principal_iff.mpr p]

theorem price_stop_after (A : Table) (f : ℕ) : f < priceStop A f := by
  rw [priceStop]
  cases principal A f with
  | none => exact Nat.lt_succ_self _
  | some y =>
    obtain ⟨m,h⟩ := y
    simp only [cutAt,rawStop];split_ifs <;> omega

theorem price_stop_end (o : A.Ordered) (l : f < A.n) : priceStop A f ≤ A.n := by
  rw [priceStop]
  cases v : principal A f with
  | none => exact l
  | some y =>
    obtain ⟨m,h⟩ := y
    simp only [cutAt]
    split
    next t => exact ((raw_ranges o t).end_le l).2.1
    split
    next p =>
      split
      next u =>
        have e : entry f ground ∈ records A (f+3) := by rw [u.1];simp [mirror]
        exact Table.bound ((has _).mp e).bit
      exact Table.bound p.body.bit
    split
    next u => exact Table.bound u.1.bit
    exact l

theorem price_stop_second (u : A secondRow f (f+1)) : priceStop A f = f+1 := by
  rw [priceStop]
  cases v : principal A f with
  | none => rfl
  | some y =>
    obtain ⟨m,h⟩ := y
    have b : ¬ EmptyDual A f m h := fun w => first_lt.not_ge ((mirror_low w.copy).high u)
    have c : ¬ largeLeaf A f m h := fun w => first_lt.not_ge (w.1.high u)
    simp only [cutAt,if_neg (full_at_second u m h),if_neg b,if_neg c]

theorem price_stop_strict (p : Issuer A f m h) (t : after A f < limit f m h) :
    priceStop A f = rawStop A f m h := by rw [price_stop p,cutAt,if_pos t]

theorem price_stop_post (p : LastPaid A r m H) (b : Band A H r g) (v : 0 < g.deg)
    (e : LastPaid A (r+1) r g) (u : Quiet A r r ground (initial H r)) :
    priceStop A (r+1) = post A r H :=
  (price_stop_strict ⟨(b.source p e v).2.1,e,v⟩ ((direct_test p b v).mp u)).trans (raw_post p b v u)

theorem price_stop_isolated (p : Issuer A f m h) (t : Isolated A f m h) : priceStop A f = f+3 := by
  have v : ¬ extraLeaf A f m h := fun u => t.last u.1
  rw [price_stop p,cutAt,if_neg (t.full p),if_pos (isolated_iff.mp t).1,if_neg v]
end
end R5Z.Fee.Pieces
