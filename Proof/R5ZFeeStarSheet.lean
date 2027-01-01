import R5ZFeeStarIssue
/-! 真实发出表中额外组的整件、晚延长和已经过的组均自动定价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α}
  {A B : Table} {q d x i m j k : ℕ} {g h P G H : Addr} {a b : Row}

theorem not_last (v : CopyAt A B q d x) (y : a ∈ rows B (x+d)) (e : old A x q d a ≠ true) :
    ¬ LastPaid B (x+d) a.2 a.1 := by
  obtain ⟨b,u,_,_,z,_⟩ := locate v y e
  exact fun p => z.not_ge (p.high (mem_rows.mp (moved_mem v u)).1)

theorem GroupAt.earlier (r : GroupAt A B x q d a b P G) (v : CopyAt A B q d x) :
    ¬ LastPaid B (x+d) a.2 a.1 := by
  have t := r.kind.elim (fun e => e.le) (fun e => e.1.le)
  exact fun p => (t.trans_lt r.bound).not_ge (p.high (mem_rows.mp (moved_mem v r.src)).1)

theorem Window.opened_past (w : Window A B q d h) (v : CopyAt A B q d x)
    (l : x ≤ q+d) (c : M.Accepted B) (r : GroupAt A B x q d a b P G)
    (u : P ≠ .sky) (p : P ≤ h) :
    OpenBand M.name (posted M B (x+d)) (q+d) (P.deg-1) G a.2 (move q d b) := by
  constructor
  · intro z b y
    have f := not_last v r.actual r.new_root
    change ¬ LastPaid B (x+d) a.2 G at f
    simp only [posted,f,if_false,Sheet.nominal,z,if_true,List.mem_singleton] at y
    obtain rfl := y
    obtain ⟨t,j⟩ := r.bounds.parent u
    exact old_band c _ t (by omega)
  obtain ⟨i,g,m,y,e,z⟩ := w.charge r l M
  have b' := r.loc
  rw [r.low] at b'
  have w' := (w.same.loc w.last.earlier).mp b'
  have s := w'.prefix.resolve_left u
  have t := (Addr.permits_iff u).mp w'.valid.2.2
  have oldP : B P P.q (q+d) := (w.last.eq (Table.lt s)).mpr s
  have eq := map_left (d:=d) w'.valid.1 w'.valid.2.1
  have lt := eq.symm.trans_lt (((shiftMono q d).monotone p).trans_lt e)
  rw [z,r.low,Addr.map_tip,eq,push_at,opened M m oldP t y lt]
  exact ⟨_,List.mem_cons_self,le_rfl⟩

theorem sheet_rates (w : Window A B q d h) (v : CopyAt A B q d x)
    (l : x ≤ q+d) (c : M.Accepted B) {read : α → List ℕ} (o : Monotone read)
    (active : ∀ ⦃a b P G t⦄, GroupAt A B x q d a b P G → h = P.tip q t →
      Current read B q d t M.name (posted M B (x+d)) P G a.2 (move q d b)) :
    Rates A B q d x h (posted M B (x+d)) M.name read := by
  refine ⟨M.mono,M.pos,o,?_,?_,?_,active⟩
  · intro a y e t
    rw [posted,if_neg (not_last v y e),Sheet.nominal,if_neg t.ne']
  · intro a b P G r y t z u
    rw [posted,if_neg (r.earlier v),Sheet.nominal,if_pos t,List.mem_singleton] at u
    subst z
    obtain ⟨_,_,m,n⟩ := r.kind.resolve_left y.ne
    exact (old_deg M _ _ m).trans_le n
  intro a b P G r u z _ _ _ _ _ _
  exact w.opened_past v l c r u z
end R5Z.Failure.FeeStar
