import R5ZFeeBaseName
/-! §7.2 副列主判据。底父只取一裸时，更高者最多在原父上，最后一低位也由末高父支付。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

structure LastLow (A : Table) (x m : ℕ) (h : Addr) : Prop where
  paid : Pays (col A x) h m
  zero : h.deg = 0
  top : ∀ ⦃i g⦄, Pays (col A x) g i → g.deg = 0 → g ≤ h

theorem Issuer.at_low (p : Issuer A f m h) (d : Direct A f x) (l : SlotMax A x f ground)
    (b : A g i x) (t : ground < g) : i ≤ m := by
  have u := (d.2 ⟨_,b⟩).lt_of_ne (fun v => t.not_ge (l.high (by rw [← v];exact b)))
  by_contra! n
  obtain ⟨j,a,z,_,v,_⟩ := Table.order l.bit u b (fun e => n.not_ge (p.direct.2 ⟨_,e⟩))
  exact (n.trans z).not_ge (p.direct.2 ⟨_,v⟩)

theorem Issuer.lastLow (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h) (d : Direct A f x) (l : SlotMax A x f ground)
    (b : LastPaid A x m g) (t : 0 < g.deg) : LastLow A x m (low g m) := by
  obtain ⟨v,_,_,z⟩ := owner_low b.paid.1 t
  have w := first_lt.trans (s.group o b.paid.1 t)
  refine ⟨⟨v,fun ⦃_⦄ e => p.at_low d l e w⟩,z,?_⟩
  intro i a r n
  by_contra! y
  have eq := le_antisymm (p.at_low d l r.1 (w.trans y))
    (payer_antitone (A.fits x) r b.paid (b.high r.1))
  subst i
  exact (base_interval b.paid.1 t r.1 y (b.high r.1)).2.1.ne' n

structure Subsidiary (A : Table) (f m : ℕ) (h : Addr) (x : ℕ) (g : Addr) : Prop where
  direct : Direct A f x
  lowChild : SlotMax A x f ground
  endAt : LastPaid A x m g
  positive : 0 < g.deg
  group : low g m = low h m

theorem Issuer.sub_record (p : Issuer A f m h) (k : Subsidiary A f m h x g) :
    records A x = [entry f ground,entry m g] := by
  have lt := p.direct.1.left
  have pos := (ground_le (Table.valid k.endAt.paid.1)).lt_of_ne (by
    intro b;have := k.positive;rw [← b] at this;exact Nat.lt_irrefl _ this)
  have first : entry f ground ∈ records A x := (has _).mpr
    ⟨k.lowChild.bit,fun ⦃_⦄ b => k.lowChild.high b,fun ⦃_ _⦄ e y => (e.not_ge (k.direct.2 ⟨_,y⟩)).elim⟩
  have last : entry m g ∈ records A x := (has _).mpr
    ⟨k.endAt.paid.1,fun ⦃_⦄ b => k.endAt.high b,fun ⦃_ _⦄ e y =>
      lt_of_not_ge fun t => e.not_ge (p.at_low k.direct k.lowChild y (pos.trans_le t))⟩
  apply (Outer.sorted _ _).eq_of_mem_iff
  · exact List.pairwise_cons.mpr ⟨fun z e => by
      obtain rfl := List.mem_singleton.mp e
      exact Prod.Lex.lt_iff.mpr (.inl lt),by simp⟩
  intro a
  rw [List.mem_cons,List.mem_singleton]
  refine ⟨?_,fun t => t.elim (fun e => e.symm ▸ first) (fun e => e.symm ▸ last)⟩
  intro t
  have y := (has a).mp t
  rcases (k.direct.2 ⟨_,y.bit⟩).eq_or_lt with e|e
  · left
    have w : (ofLex a).2 = ground := le_antisymm (k.lowChild.high (by rw [← e];exact y.bit)) (ground_le (Table.valid y.bit))
    exact ofLex.injective (Prod.ext e w)
  have u := p.at_low k.direct k.lowChild y.bit (y.later e k.lowChild.bit)
  have eq := u.eq_or_lt.resolve_right fun b => (y.later b k.endAt.paid.1).not_ge (k.endAt.high y.bit)
  exact .inr (ofLex.injective (Prod.ext eq (le_antisymm (k.endAt.high y.bit) (y.top (by rw [eq];exact k.endAt.paid.1)))))
end
end R5Z.Fee.Pieces
