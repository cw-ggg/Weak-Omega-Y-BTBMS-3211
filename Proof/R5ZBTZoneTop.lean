import R5ZBTZoneInterval

/-! 最大 ε 叶跨越的每一个 ε 门槛都等价于整片弱区名字跨越该门槛。 -/
set_option maxHeartbeats 1400000
namespace R5ZBTZone
open BTBMS (Forest)
open R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Z.Cantor (B leaves b_score supported top top_eq first_mem Table.Valid)
open R5Z.Cantor.BT (cnf read)
variable {a b e x : Cut} {d v : Forest}

def Standard (d : Forest) := ∀ v ∈ names d, Native v

theorem valid (s : Standard d) : R5Z.Cantor.Table.Valid B.score (atoms d) := by
  refine R5Z.Cantor.Table.valid ?_ ?_
  · intro u v x y
    have z := R5Z.Cantor.blt _ _ x y
    rw [R5Z.Cantor.Blt,decide_eq_true_eq] at z
    exact (@decide_eq_true_iff (u < v) (@LinearOrder.toDecidableLT Forest inferInstance u v)).trans z
  intro t h
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,rfl⟩ := s _ m
  exact (read x).1

theorem sound (s : Standard d) (h : v ∈ atoms d) :
    ∃ e : Cut, v = e.val.val ∧ leaf e.val.val := by
  obtain ⟨e,rfl,k⟩ := B.fixed ((valid s).fixed _ h)
  exact ⟨e,rfl,(leaf_iff _).mpr k⟩

theorem epsilon (s : Standard d) (h : Occurs d e) : leaf e.val.val := by
  have k := (valid s).fixed _ h
  rw [b_score] at k
  exact (leaf_iff _).mpr k

theorem part_le (h : e.val.val ∈ leaves (cnf x.val.val).term) : e.val.val ≤ x.val.val := by
  obtain ⟨k,j⟩ := read x
  have t := (supported k _ h).2
  rw [b_score,j] at t
  exact le_of_not_gt (fun f => t.not_gt ((R5TriProbe.compare _ _).mpr f))

theorem contained (s : Standard d) (h : Occurs d e) :
    ∃ x : Cut, x.val.val ∈ names d ∧ e.val.val ≤ x.val.val := by
  obtain ⟨v,m,k⟩ := mem_atoms.mp h
  obtain ⟨x,rfl⟩ := s _ m
  exact ⟨x,m,part_le k⟩

theorem top_crosses (u : leaf a.val.val) (l : a.val.val ≤ x.val.val) :
    ∃ e : Cut, top (cnf x.val.val) = some e.val.val ∧ leaf e.val.val ∧
      a.val.val ≤ e.val.val ∧ e.val.val ≤ x.val.val := by
  obtain ⟨k,j⟩ := read x
  have r : R a ≤ R x := le_of_not_gt (fun t => l.not_gt ((R5TriProbe.compare _ _).mp t))
  obtain ⟨v,f,g⟩ := k.find ((leaf_iff _).mp u) (r.trans_eq j.symm)
  obtain ⟨e,rfl,t⟩ := B.fixed (supported k _ (first_mem f)).1
  rw [B.read] at g
  refine ⟨e,?_,(leaf_iff _).mpr t,?_,part_le (first_mem f)⟩
  · rw [top,top_eq (cnf _).bound];exact f
  exact le_of_not_gt (fun h => g.not_gt ((R5TriProbe.compare _ _).mpr h))

theorem crosses (s : Standard d) (u : leaf a.val.val) :
    (∃ v ∈ names d, a.val.val ≤ v) ↔ ∃ e, Occurs d e ∧ a.val.val ≤ e.val.val := by
  constructor
  · rintro ⟨v,m,l⟩
    obtain ⟨x,rfl⟩ := s v m
    obtain ⟨e,f,_,k,_⟩ := top_crosses u l
    rw [top,top_eq (cnf _).bound] at f
    exact ⟨_,mem_atoms.mpr ⟨_,m,first_mem f⟩,k⟩
  rintro ⟨e,h,l⟩
  obtain ⟨x,m,g⟩ := contained s h
  exact ⟨_,m,l.trans g⟩

theorem under_iff (s : Standard d) (u : leaf a.val.val) :
    (∀ v ∈ names d, v < a.val.val) ↔ ∀ e, Occurs d e → scanLetters e.val.val < scanLetters a.val.val := by
  have eq (e : Cut) (h : Occurs d e) : scanLetters e.val.val < scanLetters a.val.val ↔
      e.val.val < a.val.val :=
    (scan_rank (epsilon s h).1 u.1).trans (R5TriProbe.compare _ _)
  simp only [forall_congr' (fun e => forall_congr' (eq e))]
  exact not_iff_not.mp (by push Not;exact crosses s u)
end R5ZBTZone
