import R5ZHistPrefixInside
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem receiptSafe (h : Sync w 1 g j m v) (u : (p,H) ∈ receipt g m g.s) : ∃ U, H = shift w 1 U := by
  have e : (p,relKey m.z H) ∈ priceRow m.z (receipt g m g.s) := List.mem_map.mpr ⟨_,u,rfl⟩
  rw [receipt_row h.left (List.prefix_refl _)] at e
  obtain ⟨k,r,a⟩ := List.mem_map.mp e
  obtain ⟨D,t⟩ := h.early k r
  have z : relKey m.z H = relKey w D := (Prod.mk.inj a).2.symm.trans t
  have l := h.base.trans_lt h.left.1
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show w+1 ≤ m.z from l)
  refine ⟨shift w d D,?_⟩
  have eq := gap_comp 1 (le_refl w) (Nat.le_add_right w d) D
  rw [show w+d-w=d by omega,show w+d+1-w=1+d by omega] at eq
  rw [eq,← mount_relative,← Nat.add_assoc,← f,← z]
  exact ((mount_relative m.z 0 H).trans (shift_zero _ H)).symm

theorem hitReceipt (h : Sync w 1 g j m v)
    (last : q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ Hit w H J)
    (fin : Finish A J K)
    (old : single (move w 1 l ++ (q,H)::c) ≤ single (move w 1 (receipt g m g.s))) :
    single (l ++ [(p,K)]) ≤ single (receipt g m g.s) := by
  have hit : Hit w (original w [] l q H c []) (lastBit [] l p J) := by
    rcases last with ⟨rfl,rfl,rfl⟩|⟨rfl,k⟩
    · exact .here _ _ _ _ _
    exact .inside _ _ _ _ _ k
  have low : single (l ++ [(p,J)]) ≤ single (receipt g m g.s) := by
    change lastBit [] _ _ _ ≤ _
    rw [← hit.project,project_le,single,Phys.shift_cols,List.map_singleton];exact old
  by_contra! bad
  obtain ⟨Y,T,y,le,lt⟩ := column_interval low bad
  obtain ⟨U,rfl⟩ := receiptSafe (p := p) (H := Y) h (by rw [y];simp)
  rcases last with ⟨_,_,rfl⟩|⟨_,k⟩
  · have ek : K = Tree.empty := fin.elim id (fun t => close_same t .empty)
    exact lt.not_ge (ek.trans_le le)
  exact lt.not_ge ((project_le _ _ _).mp ((hitAgain k fin).trans_le ((project_le _ _ _).mpr le)))
end R5Z.HistPrefix
