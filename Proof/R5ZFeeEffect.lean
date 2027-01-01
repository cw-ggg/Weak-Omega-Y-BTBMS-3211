import R5ZFeeTurnRows
/-! §7.2 饱和主点的实际有效次数。未满仍保留原次，支付时只收至组底。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f n : ℕ} {g h H : Addr}

def effective (A : Table) (f m : ℕ) (h : Addr) :=
  if pricePlus A f then if v : Lowered A f m h then v.2.choose.deg else h.deg else h.deg

theorem effective_lower (a : pricePlus A f) : effective A f m h < h.deg ↔ Lowered A f m h := by
  rw [effective,if_pos a];split
  next p => exact iff_of_true p.2.choose_spec.2.2.2 p
  next p => exact iff_of_false (lt_irrefl _) p

theorem effective_at (p : Issuer A f m h) (a : pricePlus A f) (l : SlotMax A (f+1) f ground)
    (s : SlotMax A (f+1) m g) (u : low g m = low h m) (t : 0 < g.deg) :
    effective A f m h = g.deg := by
  rw [effective,if_pos a]
  split
  next b =>
    have w := b.2.choose_spec.1
    exact congrArg Addr.deg (le_antisymm (s.high w.bit) (w.high s.bit))
  next b =>
    have v := p.restored l le_rfl p.direct.1.left s.bit
    rcases (p.last.high v).eq_or_lt with e|e
    · exact congrArg Addr.deg e.symm
    have k := (owner_low p.last.paid.1 p.positive).2.2.1
    have y := (ground_le (Table.valid s.bit)).lt_of_ne (by
      intro e;rw [← e] at t;exact Nat.lt_irrefl _ t)
    have z : Issued A (f+1) (low h m) g := by rw [Issued,k];exact ⟨(p.last_parent l s y).paid,t,u⟩
    exact (b ⟨l,g,s,u,t,issued_rise (issued_here p.last.paid p.positive) z e⟩).elim

theorem effective_stop (p : Issuer A f m h) (a : pricePlus A f) (u : Subsidiary A f m h (f+1) g) :
    effective A f m h = g.deg :=
  effective_at p a u.lowChild ⟨u.endAt.paid.1,fun ⦃_⦄ v => u.endAt.high v⟩ u.group u.positive

/-- 按原行判定的四个饱和来源及各自的有效次数。 -/
def opening (A : Table) (f m : ℕ) (h : Addr) (n : ℕ) :=
  (∃ g, RowTurn A f m h g ∧ n = g.deg) ∨
  (A secondRow f (f+1) ∨ A ground f (f+1) ∧ mismatch A f m) ∧ n = h.deg ∨
  (∃ g, programSub A f m h (f+1) g ∧ 1 < g.deg ∧ n = g.deg) ∨
  reachesName A f m h ∧ (¬ singletonDual A f m ∨ oneCopy A f m h (f+3)) ∧ n = 1

theorem opening_iff (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f) (p : Issuer A f m h) :
    opening A f m h n ↔ pricePlus A f ∧ effective A f m h = n := by
  have k := price_program s o z p
  constructor
  · rintro (⟨g,r,rfl⟩|⟨c,rfl⟩|⟨g,u,w,rfl⟩|⟨t,r,rfl⟩)
    · have b := r.band p
      have a := k.mpr (.inl (.inl ⟨_,b⟩))
      exact ⟨a,effective_at p a b.1 b.2.1 b.2.2.1 b.2.2.2.1⟩
    · have a := k.mpr (.inl (.inr c))
      have q := c.elim id (fun t => mismatch_second s o z p t.1 t.2)
      have l : ¬ Lowered A f m h := fun t => first_lt.not_ge (t.1.high q)
      exact ⟨a,by rw [effective,if_pos a,dif_neg l]⟩
    · have a := k.mpr (.inr (.inl ⟨_,u,w⟩))
      exact ⟨a,effective_stop p a ((sub_iff s o p).mp u)⟩
    obtain ⟨g,u,w⟩ := t.1
    have a := k.mpr (.inr (.inr ⟨t,r⟩))
    exact ⟨a,(effective_stop p a ((sub_iff s o p).mp u)).trans w⟩
  rintro ⟨a,rfl⟩
  rcases k.mp a with (⟨g,b⟩|c)|⟨g,u,w⟩|⟨t,r⟩
  · exact .inl ⟨_,b.rows s o p,effective_at p a b.1 b.2.1 b.2.2.1 b.2.2.2.1⟩
  · have q := c.elim id (fun t => mismatch_second s o z p t.1 t.2)
    have l : ¬ Lowered A f m h := fun t => first_lt.not_ge (t.1.high q)
    exact .inr (.inl ⟨c,by rw [effective,if_pos a,dif_neg l]⟩)
  · exact .inr (.inr (.inl ⟨_,u,w,effective_stop p a ((sub_iff s o p).mp u)⟩))
  obtain ⟨g,u,w⟩ := t.1
  exact .inr (.inr (.inr ⟨t,r,(effective_stop p a ((sub_iff s o p).mp u)).trans w⟩))
end
end R5Z.Fee.Pieces
