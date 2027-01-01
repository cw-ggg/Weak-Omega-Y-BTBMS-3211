import R5ZFeeLowMirror
/-! 紧后一裸孩子到本组正次后，或同组终止，或在更低次数处立即转往早父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

theorem Issuer.replay_top (p : Issuer A f m h) (l : SlotMax A (f+1) f ground)
    (v : A h m (f+1)) : LastPaid A (f+1) m h := by
  have a := (ground_le (Table.valid v)).lt_of_ne (by
    intro e;have b := p.positive;rw [← e] at b;exact Nat.lt_irrefl _ b)
  have all : ∀ ⦃i g⦄, A g i f → A g i (f+1) := by
    intro i g w
    rcases (p.direct.2 ⟨_,w⟩).eq_or_lt with rfl|k
    · exact Table.lower v (Table.loc w) (p.last.high w)
    exact (Table.branch v k (p.last.high w)).mpr ((Table.branch p.last.paid.1 k (p.last.high w)).mp w)
  refine ⟨⟨v,fun ⦃_⦄ w => p.before_payer l a w⟩,?_⟩
  intro i g y
  by_contra! t
  have k := p.before_payer l (a.trans t) y
  obtain ⟨_,_,_,_,v,n⟩ := Table.order l.bit (k.trans_lt p.direct.1.left) y (fun z => t.not_ge (p.last.high z))
  exact n (all v)

def TurnBand (A : Table) (f m : ℕ) (h g : Addr) := SlotMax A (f+1) f ground ∧
  SlotMax A (f+1) m g ∧ low g m = low h m ∧ 0 < g.deg ∧ g.deg < h.deg ∧ Continued A (f+1) g

theorem same_terminal (p : Issuer A f m h) (l : SlotMax A (f+1) f ground)
    (t : A (raisedOne m h) m (f+1)) :
    ∃ g, TurnBand A f m h g ∨ Subsidiary A f m h (f+1) g := by
  obtain ⟨g,v⟩ := slotMax (show A.BelowCol m (f+1) from ⟨_,t⟩)
  have u := p.restored l le_rfl p.direct.1.left v.bit
  have z := p.last.high u
  have k := (raised_spec p.last.paid.1 p.positive).2.2.1.trans_le (v.high t)
  obtain ⟨same,pos,_⟩ := base_interval p.last.paid.1 p.positive v.bit k z
  have a := (ground_le (Table.valid (owner_low p.last.paid.1 p.positive).1)).trans_lt k
  have j := p.last_parent l v a
  refine ⟨g,?_⟩
  by_cases w : Continued A (f+1) g
  · have less : g < h := z.lt_of_ne (by
      rintro rfl
      obtain ⟨_,_,l0,y⟩ := w
      exact l0.not_ge ((p.replay_top l v.bit).high y))
    have r := (owner_low p.last.paid.1 p.positive).2.2.1
    have i : Issued A f (low h m) h := by rw [Issued,r];exact ⟨p.last.paid,p.positive,rfl⟩
    have i' : Issued A (f+1) (low h m) g := by rw [Issued,r];exact ⟨j.paid,pos,same⟩
    exact .inl ⟨l,v,same,pos,issued_rise i i' less,w⟩
  exact .inr ⟨⟨⟨_,l.bit⟩,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩,l,
    ⟨j.paid,fun ⦃_ _⦄ b => le_of_not_gt fun a => w ⟨_,_,a,b⟩⟩,pos,same⟩

theorem turn_starts (p : Issuer A f m h) (t : TurnBand A f m h g) :
    A (raisedOne m h) m (f+1) ∧ (∀ ⦃i a⦄, g < a → A a i (f+1) → i < m) := by
  obtain ⟨l,v,k,z,_⟩ := t
  have a := (ground_le (Table.valid v.bit)).lt_of_ne (by
    intro e;rw [← e] at z;exact Nat.lt_irrefl _ z)
  refine ⟨?_,fun ⦃_ _⦄ u y => lt_of_not_ge fun n => u.not_ge ((p.last_parent l v a).high n y)⟩
  rw [same_base p.last.paid.1 p.positive v.bit z k.symm]
  exact (raised_spec v.bit z).1

theorem turn_no_sub (t : TurnBand A f m h g) (s : Subsidiary A f m h (f+1) H) : False := by
  obtain ⟨_,v,_,_,_,_,_,u,y⟩ := t
  exact u.not_ge ((s.endAt.high y).trans (v.high s.endAt.paid.1))

theorem turn_lower (t : TurnBand A f m h g) : Lowered A f m h :=
  ⟨t.1,g,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1⟩
end
end R5Z.Fee.Pieces
