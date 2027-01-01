import R5ZFeeGateEnd
/-! 仍未满的本组末树，在加一表中以一枚空副列结束。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {q d x i u v m f y z : ℕ} {g h : Addr} {L : List (ℕ × ℕ)} {s : Symbol}

theorem Replicas.final (a : Replicas A s y L (x+1)) (l : y ≤ x) :
    ∃ u v, RootRange A s u (x+1) ∧ y ≤ u ∧ L = v ++ [(u,x+1)] := by
  generalize e : x+1 = k at a
  induction a with
  | nil => omega
  | @cons a b z T t r ih =>
    have c := (r.end_le t.bound).1
    rcases c.eq_or_lt with w|w
    · subst z
      cases r with
      | nil => exact ⟨_,[],t,le_rfl,rfl⟩
      | cons h k => exact (h.nonempty.not_ge ((k.end_le h.bound).1.trans_eq w.symm)).elim
    obtain ⟨u,v,k,b0,p⟩ := ih (by omega) e
    exact ⟨_,(a,b)::v,k,t.nonempty.le.trans b0,by rw [p,List.cons_append]⟩

namespace Pieces

theorem terminal_copy (s : Anchors A) (o : A.Ordered) (k : Local A q) (l : q ≤ f)
    (p : Issuer A f m h) (b : A ground f x) (a : A (raisedOne m h) m x)
    (n : ¬ pricePlus A f) (last : A.n = x+1) :
    after A f < limit f m h ∧ rawStop A f m h = x+1 ∧ records A x = mirror f m h ∧
      ∃ V, rawRanges A f m h = V ++ [(x,x+1)] := by
  have t := gate_private o p b a s n last
  have r := raw_ranges o t
  obtain ⟨u,v,_⟩ := r.end_le (Table.bound p.last.paid.1)
  have y : rawStop A f m h = x+1 := by
    apply le_antisymm (v.trans_eq last)
    by_contra! y
    exact (raw_before t (by omega)).not_ge (reaches_mirror o p b a u (by omega))
  rw [y] at r
  obtain ⟨i,V,u,_,e⟩ := r.final (Table.lt b)
  rcases (Nat.lt_succ_iff.mp u.nonempty).eq_or_lt with eq|z
  · subst i;exact ⟨t,y,u.starts,V,e⟩
  have i0 := ((mirror_iff p).mp u.starts).choose_spec.1.direct.1.left
  have d := copy_silent o k l p t u.starts ((u.span x).mpr ⟨z,Nat.lt_succ_self _⟩)
    le_rfl (p.direct.1.left.trans i0).le a
  exact ((raised_spec p.last.paid.1 p.positive).2.2.1.not_ge
    (d.trans (ground_le (Table.valid (owner_low p.last.paid.1 p.positive).1)))).elim
end Pieces
end
end R5Z.Fee
