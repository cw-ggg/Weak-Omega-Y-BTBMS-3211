import R5ZBTZoneStrict

/-! 叶表的可执行来回改名、空片边界和接入后严格支撑非空的实例。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTZone
open BTBMS R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
open R5PointAnchor (mixed L)
open R5TriProbe (R)
open R5Z.Cantor
open R5Z.Cantor.BT (cnf)
variable {d v : Forest} {x : Cut}

theorem roundtrip (h : v ∈ names d) :
    ∃ t : Small.Label, Table.compress (atoms d) (cnf v) = some t ∧
      ∃ u, Table.expand (atoms d) t = some u ∧ u.term = (cnf v).term := by
  obtain ⟨t,k⟩ := Table.full (List.mem_map_of_mem (f:=cnf) h)
  exact ⟨t,k,(Table.roundtrip (Table.sorted _) _ _).mp ⟨t,k,rfl⟩⟩

theorem empty_names : names (mount Tree.empty) = [] := by
  rw [names_eq (cs:=[]) rfl,unfold_scan];rfl

theorem empty_strict : strictSupport (mount Tree.empty) = [] := by
  have u : visits (BTBMS.Scan.mu (mount Tree.empty)+1) (mount Tree.empty) = [] := rfl
  rw [strictSupport,support,best,u];rfl

theorem empty_formula : LeafFormula Occurs (mount Tree.empty) := by
  refine ⟨?_,.inl empty_strict⟩
  intro e h;rw [Occurs,mem_atoms,empty_names] at h;simp at h

theorem supplied_formula (v : Supplied (mount x.val.val)) : LeafFormula Occurs (mount x.val.val) := by
  rcases (show 0 ≤ R x from bot_le).eq_or_lt with h|h
  · rw [empty.mpr h.symm];exact empty_formula
  exact whole_formula h v

theorem supplied_strict (v : Supplied (mount x.val.val)) :
    strictSupport (mount x.val.val) = readSupport (mount x.val.val) := by
  apply read_strict _ (supplied_formula v)
  rcases (show 0 ≤ R x from bot_le).eq_or_lt with h|h
  · rw [empty.mpr h.symm,Standard,empty_names];simp
  exact mounted_standard h

theorem seed : ∃ b : Cut, Admission L b (mount L.val.val) ∧ R b < R mixed ∧
    strictSupport (mount L.val.val) = [lift L.val.val] ∧
    (∀ e, Occurs (mount L.val.val) e ↔ e = L) := by
  have f := R5PointAnchor.strict
  obtain ⟨b,g,t⟩ := mount_admission (x:=L) (f.1.trans (f.2.1.trans f.2.2.1))
  refine ⟨b,g,t,?_⟩
  rw [mount_direct ((strong_raw _).mp left_leaf.1).1]
  exact ⟨direct_nonempty left_leaf left_high,fun _ => direct_occurs left_leaf⟩
end R5ZBTZone
