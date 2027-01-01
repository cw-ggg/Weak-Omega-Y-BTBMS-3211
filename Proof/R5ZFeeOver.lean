import R5ZFeeLowExit
/-! 落点已经覆盖旧最高行。下一列严格超过最后晚父位的原生地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {H h b : Addr} {x q d j v m : ℕ}

def Taken (A : Table) (q : ℕ) (b : Addr) := ∀ ⦃i g⦄, A g i q → g ≤ b

theorem PeakLate.last (r : LastReturn A q x) (p : PeakLate A q x v b) (k : Taken A q b) :
    LastPaid A x v b := by
  refine ⟨p.paid,?_⟩
  intro i g t
  rcases lt_or_ge i q with l|l
  · exact k ((r.eq l).mp t)
  exact p.high l t

theorem fast_step (f : First A q d j) (o : A.Ordered) (t : 1 < d) (p : PeakLate A q (q+d) v b) :
    ∃ g, A g q (q+1) ∧ b < g := by
  obtain ⟨i,g,k,l,h,n⟩ := (f.last o).diff o (Nat.lt_succ_self _) (by omega)
  obtain rfl := le_antisymm (Nat.lt_succ_iff.mp l) k
  exact ⟨_,h,(f.last o).gap o (Table.loc h) n p.late p.paid.1⟩

theorem short_over (f : First A q 1 j) (o : A.Ordered) (p : PeakLate A q (q+1) v b)
    (k : Taken A q b) : ∃ g, A g (q+1) (q+2) ∧ b < g := by
  have u := f.within o
  have e : j = q+1 := by omega
  subst j
  have y := p.paid.1
  have h := p.late
  have ev : v = q := le_antisymm (Nat.lt_succ_iff.mp (Table.lt y)) h
  subst v
  obtain ⟨_,w⟩ := f.forecast
  have z := w.next f.over.start le_rfl y
  have r := p.last (f.last o) k
  rcases (Table.loc y).atCol with old|⟨a,t,eq,_⟩
  · have fixed := early_map (d:=1) old (Table.lt old)
    rw [fixed] at z
    by_contra! n
    have s : SlotMax A (q+2) (q+1) b := ⟨z,fun ⦃_⦄ t => n _ t⟩
    obtain ⟨_,_,_,a⟩ := (over_iff o (over_root f.over).1 f.over.width).mp f.over
    rw [one_record r,one_record (top_end r s)] at a
    simp only [List.map_singleton,moved,entry,ofLex_toLex,push_at,fixed,lt_self_iff_false] at a
  subst b
  refine ⟨_,z,?_⟩
  rw [Addr.map_tip,map_left (Table.valid y).1 (Table.valid y).2.1,push_at]
  exact Addr.tip_left _ (Nat.lt_succ_self _) _ _

theorem over_late (f : First A q d j) (o : A.Ordered) (p : PeakLate A q (q+d) v b)
    (k : Taken A q b) : ∃ g, A g (q+d) (q+d+1) ∧ b < g := by
  have y := f.over.width
  rcases (show 1 ≤ d from y).eq_or_lt with rfl|t
  · exact short_over f o p k
  obtain ⟨g,a,u⟩ := fast_step f o t p
  obtain ⟨_,w⟩ := f.forecast
  have h := w.next f.over.start le_rfl a
  rw [Nat.add_right_comm q 1 d] at h
  exact ⟨_,h,u.trans_le (raised _ _ _)⟩

theorem cover_top (f : First A q d j) (o : A.Ordered) (p : PeakLate A q (q+d) v b)
    (r : LastPaid A q m H) : Taken A q b ↔ A H q (q+d) := by
  exact ⟨fun t => (f.last o).bound o (Table.dest r.paid.1) p.late p.paid.1 (t r.paid.1),
    fun y ⦃_ _⦄ t => (r.high t).trans (p.high le_rfl y)⟩
end
end R5Z.Fee
