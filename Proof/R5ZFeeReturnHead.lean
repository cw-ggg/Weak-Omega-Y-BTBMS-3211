import R5ZFeeRecur
/-! 短返回的第一格控制下一次同父收费的档次。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x i r m d : ℕ} {H h g : Addr} {X : List ℕ}

theorem lead_record (s : SlotMax A (r+1) r g) : ∃ L, records A (r+1) = entry r g :: L := by
  have y : entry r g ∈ records A (r+1) := (has _).mpr
    ⟨s.bit,fun ⦃_⦄ y => s.high y,fun ⦃_ _⦄ v t => (v.not_ge (Nat.lt_succ_iff.mp (Table.lt t))).elim⟩
  obtain ⟨t,L,k⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem y)
  have u := sorted A (r+1)
  rw [k] at u y ⊢
  have b := (has t).mp (k.symm ▸ List.mem_cons_self)
  refine ⟨L,?_⟩
  rcases List.mem_cons.mp y with e|e
  · rw [e]
  have lt := (List.pairwise_cons.mp u).1 _ e
  exfalso
  apply lt.not_ge
  apply Prod.Lex.le_iff.mpr
  refine (Nat.lt_succ_iff.mp (Table.lt b.bit)).lt_or_eq.imp_right fun h => ⟨h,?_⟩
  change (ofLex t).1 = r at h
  exact s.high (h ▸ b.bit : col A (r+1) (ofLex t).2 r)

theorem one_record (p : LastPaid A (r+1) r g) : records A (r+1) = [entry r g] := by
  obtain ⟨L,e⟩ := lead_record (g:=g) ⟨p.paid.1,fun ⦃_⦄ y => p.high y⟩
  rw [e]
  cases L with
  | nil => rfl
  | cons a L =>
    have v := (has a).mp (by rw [e];simp)
    have u := sorted A (r+1)
    rw [e] at u
    have l := (List.pairwise_cons.mp u).1 _ List.mem_cons_self
    rcases Prod.Lex.lt_iff.mp l with t|⟨t,w⟩
    · exact ((v.later t p.paid.1).not_ge (p.high v.bit)).elim
    exact (w.not_ge (v.top (t.symm ▸ p.paid.1 : col A (r+1) g (ofLex a).1))).elim

theorem one_end (s : SlotMax A (r+1) r g) (e : records A (r+1) = [entry r g]) :
    LastPaid A (r+1) r g := by
  refine ⟨direct_paid s.bit,?_⟩
  intro i h b
  obtain ⟨a,t,_,y⟩ := cell_above b
  rw [e] at t
  obtain rfl := List.mem_singleton.mp t;exact y

theorem first_head (o : A.Ordered) (v : A.Return r (r+d)) (u : 0 < d)
    (n : ¬ A.Over r d (r+1)) (s : SlotMax A (r+1) r g) (w : SlotMax A (r+d+1) (r+d) h) :
    h ≤ g.map (push r d) ∧ (h = g.map (push r d) → LastPaid A (r+1) r g →
      LastPaid A (r+d+1) (r+d) h ∧ records A (r+d+1) = (records A (r+1)).map (moved r d)) := by
  have z : records A (r+d+1) ≤ (records A (r+1)).map (moved r d) := by
    by_contra! b
    apply n
    apply (over_iff o v u).mpr
    rw [show r+1+d=r+d+1 by omega]
    exact ⟨by omega,Table.bound w.bit,by omega,b⟩
  obtain ⟨T,y⟩ := lead_record s
  obtain ⟨U,x⟩ := lead_record w
  have l := z
  rw [x,y,List.map_cons] at l
  have k := (consLe.mp l).elim le_of_lt (fun t => t.1.le)
  have f : h ≤ g.map (push r d) := by
    rw [moved] at k
    simp only [entry,ofLex_toLex,push_at] at k
    exact ((Prod.Lex.le_iff.mp k).resolve_left (lt_irrefl _)).2
  refine ⟨f,?_⟩
  intro eq p
  rw [one_record p] at z ⊢
  have t : [entry r g].map (moved r d) = [entry (r+d) h] := by simp [moved,entry,eq]
  rw [t,x] at z
  have u' := le_antisymm z (List.cons_le_cons _ (Projection.nilLe _))
  exact ⟨one_end w (x.trans u'),(x.trans u').trans t.symm⟩
end
end R5Z.Fee
