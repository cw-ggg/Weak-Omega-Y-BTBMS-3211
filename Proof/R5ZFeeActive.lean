import R5ZFeeLinkNames
/-! 在高位实际返回中，所有需要核费的同末高对都在公用层。 -/
set_option autoImplicit false
set_option maxHeartbeats 2150000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {r i j k m x q d : ℕ} {H h g : Addr}

theorem Anchors.active (s : Anchors A) (o : A.Ordered) (z : publicAt A q)
    (b : A h q x) (u : secondRow < h) : A publicRow 2 x := by
  have y := (s.at_public o b u).1
  rcases z with rfl|a
  · exact Table.lower b (Loc.head _ _ _) y
  exact Table.trans a b y

theorem Anchors.old_paid (s : Anchors A) (o : A.Ordered) (z : publicAt A q)
    (w : Inside A q r) (a : A H m r) (t : 0 < H.deg) (u : m < q) : A publicRow 2 r := by
  obtain ⟨v,l⟩ := s.positive o a t
  have z : A publicRow 2 q := z.resolve_left (by omega)
  rcases w with rfl|⟨g,b⟩
  · exact z
  have h : A ground 0 q := Table.trans s.first.bit (Table.trans s.second.bit z public_lt.le) first_lt.le
  have y := Table.lower b (Loc.of_bit h) (ground_le (Table.valid b))
  obtain ⟨_,_,u⟩ := on_entry s o z y a l u (first_lt.trans v)
  exact s.active o (public_in_path u) a v

variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α}

theorem public_couple (s : Anchors A) (o : A.Ordered) (f : First A q d j)
    (z : publicAt A q) (b : A h q (q+d)) (v : secondRow < h) (p : Couple R A q d j r m H g) :
    A publicRow 2 r ∧ A publicRow 2 (r+d) := by
  have old := p.entry.old
  have before := p.entry.before
  have width := (f.within o).2
  have inside : Inside A q r := p.entry.fromQ.eq_or_lt.imp_right
    (fun l => interval o (.inr ⟨_,b⟩) l (by omega))
  have copied : Inside A (q+d) (r+d) := (Nat.add_le_add_right p.entry.fromQ d).eq_or_lt.imp_right
    (fun l => f.all_inside o b l (by omega))
  exact ⟨s.old_paid o z inside p.entry.left.paid.1 p.pos old,
    s.old_paid o (.inr (s.active o z b v)) copied p.entry.right.paid.1 p.pos (by omega)⟩
end
end R5Z.Fee
