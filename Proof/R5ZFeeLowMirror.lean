import R5ZFeeSubRecord
/-! 第一低孩子先比较是否已达本组第一正次。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

theorem low_less (p : Issuer A f m h) (l : SlotMax A (f+1) f ground) :
    records A (f+1) < mirror f m h ↔ ¬ A (raisedOne m h) m (f+1) := by
  have s := p.direct.1.left
  have z := raised_spec p.last.paid.1 p.positive
  have a := (ground_le (Table.valid (owner_low p.last.paid.1 p.positive).1)).trans_lt z.2.2.1
  have d : Direct A f (f+1) := ⟨⟨_,l.bit⟩,fun ⦃_⦄ t => Nat.lt_succ_iff.mp t.left⟩
  constructor
  · intro r y
    obtain ⟨g,w⟩ := slotMax (show A.BelowCol m (f+1) from ⟨_,y⟩)
    have b := p.last_parent l w (a.trans_le (w.high y))
    have first : entry f ground ∈ records A (f+1) := (has _).mpr ⟨l.bit,fun ⦃_⦄ u => l.high u,
      fun ⦃_ _⦄ i t => (i.not_ge (d.2 ⟨_,t⟩)).elim⟩
    have high : entry m g ∈ records A (f+1) := (has _).mpr ⟨w.bit,fun ⦃_⦄ t => w.high t,
      fun ⦃_ _⦄ e t => lt_of_not_ge fun v => e.not_ge (b.paid.2 (Table.lower t
        ((Table.localize (g:=g) t ((Table.le w.bit).trans e.le) v).mpr (Table.root w.bit)) v))⟩
    have k : entry m (raisedOne m h) ≤ entry m g := Prod.Lex.le_iff.mpr (.inr ⟨rfl,w.high y⟩)
    have gt : entry m g < entry f ground := Prod.Lex.lt_iff.mpr (.inl s)
    have t := Outer.sorted A (f+1)
    cases e : records A (f+1) with
    | nil => rw [e] at first;contradiction
    | cons u V =>
      rw [e] at first high r t
      obtain ⟨t,w⟩ := List.pairwise_cons.mp t
      rcases List.mem_cons.mp first with rfl|b
      · have v := (List.mem_cons.mp high).resolve_left gt.ne
        have y := (List.cons_lt_cons_iff.mp r).resolve_left (lt_irrefl _)
        cases V with
        | nil => contradiction
        | cons z W =>
          have z0 := (List.mem_cons.mp v).elim Eq.le (fun a => ((List.pairwise_cons.mp w).1 _ a).le)
          exact y.2.not_ge (from_single.mpr (k.trans z0))
      exact r.not_ge (show mirror f m h < u::V from List.Lex.rel (t _ b)).le
  intro n
  apply sorted_lt (a:=entry m (raisedOne m h)) (Outer.sorted _ _)
  · exact List.pairwise_cons.mpr ⟨fun z e => by
      obtain rfl := List.mem_singleton.mp e
      exact Prod.Lex.lt_iff.mpr (.inl s),by simp⟩
  · exact fun e => n ((has _).mp e).bit
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  intro z b k
  have y := (has z).mp b
  rcases (d.2 ⟨_,y.bit⟩).eq_or_lt with u|u
  · have w := le_antisymm (l.high (u ▸ y.bit : A (ofLex z).2 f (f+1))) (ground_le (Table.valid y.bit))
    exact List.mem_cons.mpr (.inl (ofLex.injective (Prod.ext u w)))
  rcases Prod.Lex.lt_iff.mp k with v|⟨v,r⟩
  · exact (v.not_ge (p.at_low d l y.bit (y.later u l.bit))).elim
  change m = (ofLex z).1 at v
  exact (n (Table.lower (v.symm ▸ y.bit : A (ofLex z).2 m (f+1))
    (Table.loc (raised_spec p.last.paid.1 p.positive).1) r.le)).elim

theorem no_low_less (s : Anchors A) (z : A publicRow 2 f) (n : ¬ A ground f (f+1)) :
    records A (f+1) < mirror f m h := by
  cases e : records A (f+1) with
  | nil => exact List.Lex.nil
  | cons a V =>
    have v := ((has a).mp (by rw [e];exact List.mem_cons_self)).bit
    apply List.Lex.rel
    apply Prod.Lex.lt_iff.mpr
    left
    have y : A ground 0 f := Table.trans s.first.bit (Table.trans s.second.bit z public_lt.le) first_lt.le
    exact (Nat.lt_succ_iff.mp (Table.lt v)).lt_of_ne fun t => n (Table.lower
      (t ▸ v : A (ofLex a).2 f (f+1)) (Loc.of_bit y) (ground_le (Table.valid v)))
end
end R5Z.Fee.Pieces
