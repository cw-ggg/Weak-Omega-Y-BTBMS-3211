import R5ZFeeRowGap
/-! 低接转父的程序条件。`ix` 是组底下标，`k` 是本父块后第一实行的下标。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f n : ℕ} {g h H : Addr} {a b : Row} {U V W : List Row}

structure RowTurn (A : Table) (f m : ℕ) (h g : Addr) : Prop where
  first : SlotMax A (f+1) f ground
  count : ∃ U V a W, rows A (f+1) = U ++ (low h m,m) :: (V ++ (g,m) :: a :: W) ∧
    (∀ z ∈ V, z.2 = m) ∧ a.2 ≠ m ∧ 0 < g.deg ∧ V.length+1 < h.deg

theorem TurnBand.rows (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h) (v : TurnBand A f m h g) :
    RowTurn A f m h g := by
  obtain ⟨l,w,c,t,z,b⟩ := v
  obtain ⟨e,y,_⟩ := owner_low w.bit t
  have j := s.group o w.bit t
  have k := first_lt.trans j
  have u := p.last_parent l w (k.trans y)
  have a : Pays (col A (f+1)) (low g m) m := ⟨e,fun ⦃_⦄ a => p.before_payer l k a⟩
  obtain ⟨U,V,W,r⟩ := row_pair (A:=A) (x:=f+1) (a:=(low g m,m)) (b:=(g,m)) (mem_rows.mpr a) (mem_rows.mpr u.paid) y
  have q := (row_gap r).gap
  have y0 := degree_count p l u.paid t
  change insideRows A (f+1) (low g m) g = V at q
  rw [q] at y0
  have w0 : W ≠ [] := by
    obtain ⟨_,_,y,v⟩ := b
    obtain ⟨_,_,e,d⟩ := lastPaid v
    exact List.ne_nil_of_mem (gap_later r e.paid (y.trans_le (e.high v)))
  obtain ⟨a,W,rfl⟩ := List.exists_cons_of_ne_nil w0
  have l0 := (row_gap r).later a List.mem_cons_self
  have bit := (mem_rows.mp (show a ∈ FeeStar.rows A (f+1) from by rw [r];simp)).1
  refine ⟨l,U,V,a,W,by rw [← c];exact r,?_,?_,t,y0.trans_lt z⟩
  · intro a x
    rw [← q] at x;exact (degree_inside p l u.paid t x).1
  exact fun e => l0.not_ge (w.high (e ▸ bit : A a.1 m (f+1)))

theorem RowTurn.band (p : Issuer A f m h) (v : RowTurn A f m h g) : TurnBand A f m h g := by
  obtain ⟨l,U,V,a,W,r,_,changeP,t,z⟩ := v
  have q := row_gap r
  have b : Pays (col A (f+1)) g m := q.last
  have w := p.restored l le_rfl p.direct.1.left b.1
  obtain ⟨c,_,_⟩ := base_interval p.last.paid.1 p.positive b.1 q.step (p.last.high w)
  have k := q.gap
  change insideRows A (f+1) (low h m) g = V at k
  rw [← c] at k
  have u := degree_count p l b t
  rw [k] at u
  have y := q.later a List.mem_cons_self
  have bit : Pays (col A (f+1)) a.1 a.2 := mem_rows.mp (show a ∈ rows A (f+1) from by rw [r];simp)
  refine ⟨l,⟨b.1,?_⟩,c,t,u.symm.trans_lt z,_,_,y,bit.1⟩
  intro H e
  by_contra! d
  have n := (ground_le (Table.valid b.1)).trans_lt d
  have v : Pays (col A (f+1)) H m := ⟨e,fun ⦃_⦄ v => p.before_payer l n v⟩
  have j := gap_later r v d
  have t : a.1 ≤ H := by
    rcases List.mem_cons.mp j with h|h
    · exact (congrArg Prod.fst h.symm).le
    have asc := rows_asc A (f+1)
    rw [r] at asc
    have r0 := (List.pairwise_cons.mp (List.pairwise_append.mp asc).2.1).2
    have r1 := (List.pairwise_cons.mp (List.pairwise_append.mp r0).2.1).2
    exact le_of_lt ((List.pairwise_cons.mp r1).1 _ h)
  exact changeP (le_antisymm (payer_antitone (A.fits _) b bit y.le) (payer_antitone (A.fits _) bit v t))

theorem transfer_iff (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h) :
    RowTurn A f m h g ↔ TurnBand A f m h g := ⟨RowTurn.band p,TurnBand.rows s o p⟩
end
end R5Z.Fee.Pieces
