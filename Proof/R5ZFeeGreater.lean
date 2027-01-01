import R5ZFeeTurnBand
/-! §7.2 高于第一判别位的三个实际分支及末低位父检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

def many (A : Table) (f m : ℕ) (h : Addr) := ∃ g, programSub A f m h (f+1) g ∧ 1 < g.deg

def mismatch (A : Table) (f m : ℕ) := ∃ g, LastPaid A (f+1) m g ∧ 0 < g.deg ∧
    ¬ ∃ a, LastLow A (f+1) m a

theorem single_low (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f)
    (t : ¬ A secondRow f (f+1)) (a : A ground f (f+1)) : SlotMax A (f+1) f ground := by
  have u : Loc A f secondRow := Loc.of_bit (Table.trans s.second.bit z public_lt.le)
  exact ⟨a,fun ⦃_⦄ y => le_of_not_gt fun b => t (Table.lower y u (s.second_floor o y b))⟩

theorem mismatch_second (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f)
    (p : Issuer A f m h) (a : A ground f (f+1)) (n : mismatch A f m) : A secondRow f (f+1) := by
  by_contra t
  obtain ⟨g,k,v,u⟩ := n
  exact u ⟨_,p.lastLow s o ⟨⟨_,a⟩,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩ (single_low s o z t a) k v⟩

theorem mirror_greater (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f) (p : Issuer A f m h) :
    mirror f m h < records A (f+1) ↔ (∃ g, TurnBand A f m h g) ∨ A secondRow f (f+1) ∨ many A f m h := by
  constructor
  · intro v
    by_cases n : A secondRow f (f+1)
    · exact .inr (.inl n)
    have a := of_not_not (fun e => v.asymm (no_low_less s z e))
    have b := single_low s o z n a
    have u := of_not_not (mt (low_less p b).mpr v.not_gt)
    obtain ⟨g,w|w⟩ := same_terminal p b u
    · exact .inl ⟨_,w⟩
    have t := w.positive
    have e : g.deg ≠ 1 := fun e => v.ne' ((mirror_iff p).mpr ⟨g,w,e⟩)
    exact .inr (.inr ⟨_,(sub_iff s o p).mpr w,by omega⟩)
  rintro (⟨g,w⟩|y|⟨g,w,c⟩)
  · refine (lt_of_not_ge ?_)
    rintro k
    rcases k.eq_or_lt with b|b
    · obtain ⟨_,a,_⟩ := (mirror_iff p).mp b
      exact turn_no_sub w a
    exact (low_less p w.1).mp b (turn_starts p w).1
  · exact above_ground y first_lt _
  have t := (sub_iff s o p).mp w
  have u := raised_spec t.endAt.paid.1 t.positive
  have gt : raisedOne m g < g := u.2.2.2.lt_of_ne (by
    intro e;have := u.2.1;rw [e] at this;omega)
  rw [p.sub_record t,mirror,same_base p.last.paid.1 p.positive t.endAt.paid.1 t.positive t.group.symm]
  exact List.Lex.cons (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,gt⟩)))
end
end R5Z.Fee.Pieces
