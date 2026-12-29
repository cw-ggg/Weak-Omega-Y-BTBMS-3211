import R5PointWeak

/-! 第 0 根及其前驱。 -/
set_option autoImplicit false
namespace R5PointWeak.Seam
open OmegaY OmegaY.Expansion OmegaY.Canonical OmegaY.Geometry OmegaY.Geometry.Frame OmegaY.PTO
set_option maxHeartbeats 1500000

variable {k t : ℕ}
abbrev Prep (k : ℕ) := Preparation [1,k] 3


variable {F : Frame}
theorem at_bottom (n : F.Normal) {u : F.Node} (r : Real u) (h : F.height u ≤ 1) :
    u = bottom n u.1 := node_eq_of_column_height n.toOrdered rfl
  ((h.antisymm (one_le_height n.toOrdered r)).trans (bottom_height n _).symm)

private theorem tail_edge {m : Mountain} (l : t ≤ k) (g : 1 < t) (b : build [1,k,t] = .ok m)
    (n : (ofMountain m).Normal) {x : Fin (ofMountain m).width} (cx : x.val = 2) :
    ∃ v, (ofMountain m).P (bottom n x) = some v ∧ v.1.val = 0 ∧
      (ofMountain m).height v = 1 ∧ (ofMountain m).value v = 1 ∧ (ofMountain m).upper v = none := by
  have y := bottom_val b n x (v:=t) (by rw [cx];rfl)
  obtain ⟨v,h⟩ := n.parent_exists (u:=bottom n x) (by omega)
  have cv : v.1.val < x.val := P_column_lt n.toOrdered h
  have d := P_value n.toOrdered h
  have r := real_of_value_pos n.toOrdered d.1
  have z : v.1.val = 0 := by
    by_contra ne
    have one : v.1.val = 1 := by omega
    have near := at_bottom n r ((P_height_le n.toOrdered h).trans_eq (bottom_height n x))
    have k' := bottom_val b n v.1 (v:=k) (by rw [one];rfl)
    have small := d.2
    rw [near,k',y] at small
    omega
  exact ⟨v,h,z,Public.zero_data n z r⟩

theorem root_zero (p : Prep k) (l : 3 ≤ k) :
    p.root = ⟨0,1⟩ ∧ p.lastTop.row = Row.bump 1 1 := by
  obtain ⟨g⟩ := p.root_geometry (by decide)
  let n := build_normal_of_success p.initial_build
  let x := g.lower.1
  have cx : x.val = 2 := g.lower_column
  have val := bottom_val p.initial_build n x (v:=3) (by rw [cx];rfl)
  obtain ⟨v,e,c,h,a,t⟩ := tail_edge l (by decide) p.initial_build n cx
  obtain ⟨w,b⟩ := n.upper_of_parent e
  obtain ⟨q,qb,hw,vw,_⟩ := n.upper_step (bottom n x) _ Nat.zero_lt_one b
  have ze := Option.some.inj (qb.symm.trans e)
  subst q
  rw [bottom_height,h,Row.B,Row.jump_self] at hw
  rw [val,a] at vw
  have rw' : Real w := by change 0 < w.2.val;rw [(upper_spec b).2];omega
  have key := (candidate_after_upper n e b).resolve_right (by rintro ⟨z,u,_⟩;rw [t] at u;contradiction)
  have par : (ofMountain p.initial).P w = some v := (P_iff n.toOrdered).mpr
    ⟨v,key,.here (by omega) (by omega)⟩
  obtain ⟨z,d⟩ := n.upper_of_parent par
  obtain ⟨q,qb,hz,vz,_⟩ := n.upper_step _ _ rw' d
  have ze := Option.some.inj (qb.symm.trans par)
  subst q
  rw [hw,h,Row.B,Row.jump_comm,Row.jump_bump,Row.bump_eq_of_jump_le (b:=1)
    (by rw [Row.jump_comm,Row.jump_bump])] at hz
  have col : z.1 = g.topNode.1 := Fin.ext (((congrArg Fin.val ((upper_spec d).1.trans
    (upper_spec b).1)).trans cx).trans g.top_column.symm)
  have last : z.2.val+1 = (ofMountain p.initial).length z.1 := by
    have sz := z.2.isLt
    by_contra ne
    have low : z.2.val+1 < (ofMountain p.initial).length z.1 := by omega
    have rwz : Real z := by change 0 < z.2.val;rw [(upper_spec d).2];omega
    have bad := n.upper_nontrivial z ⟨z.1,⟨z.2.val+1,low⟩⟩ rwz (by simp [upper,low])
    omega
  have last2 := last.trans ((congrArg (ofMountain p.initial).length col).trans g.top_last.symm)
  have top : z = g.topNode := by
    apply Executable.ref_injective
    exact congrArg₂ Ref.mk (congrArg Fin.val col) (Nat.add_right_cancel last2)
  have pen : w = g.lower := by
    apply Executable.ref_injective
    refine congrArg₂ Ref.mk (congrArg Fin.val (upper_spec b).1) ?_
    exact Nat.add_right_cancel (((upper_spec d).2.symm.trans (congrArg (fun z => z.2.val) top)).trans
      (upper_spec g.lower_upper).2)
  rw [pen,g.lower_parent] at par
  have eq := Option.some.inj par
  have idx := Public.zero_index n c (real_of_value_pos n.toOrdered (by omega : 0 < (ofMountain p.initial).value v))
  refine ⟨g.root_ref.symm.trans ((congrArg ref eq).trans (congrArg₂ Ref.mk c idx)),?_⟩
  rw [top] at hz
  exact (congrArg Cell.row g.top_cell).symm.trans hz

open OmegaY.Expansion.Dynamics

theorem y_zero (K : ℕ) : child (y K) 0 = root K := by
  apply Subtype.ext;apply Subtype.ext
  change (Dynamics.next (y K).val 0).val = _
  rw [next_zero,y_values]
  rfl

theorem y_width (K n : ℕ) (l : 1 ≤ K) : (child (y K) n).val.val.length = 2+n*2 := by
  cases n with
  | zero => rw [y_zero];rfl
  | succ n =>
    obtain ⟨p⟩ := preparation_total [K+2] 3 (by simp) (by decide)
    have run := next_run (y K).val (n+1)
    rw [y_values] at run
    have h := p.expand_length (by decide) (by omega : 0 < n+1) run
    rw [(root_zero p (by omega)).1] at h
    exact h

end R5PointWeak.Seam
