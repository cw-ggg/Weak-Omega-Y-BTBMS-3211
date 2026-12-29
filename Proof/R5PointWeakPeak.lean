import R5PointWeakTail

/-! Y 任意正次复制中第一个内部列的顶点与相邻边。 -/
set_option autoImplicit false
namespace R5PointWeak.Seam
open OmegaY OmegaY.PTO OmegaY.Geometry OmegaY.Geometry.Frame OmegaY.Expansion OmegaY.Canonical
set_option maxHeartbeats 1800000

variable {K : ℕ} (p : Prep (K+2)) (l : 1 ≤ K)

abbrev ok : 1 < 3 := by decide
noncomputable abbrev M (n : ℕ) := p.spliceMountain ok n

theorem normal (n : ℕ) : (ofMountain (M p n)).Normal :=
  expandDiagram_normal (build_success_legal p.initial_build) (p.expandDiagram_eq_spliceMountain_all ok n)

include l

theorem at_zero : p.root.column = 0 := congrArg Ref.column (root_zero p (by omega)).1

theorem high_source : ∃ u v z : (ofMountain p.reduced).Node,
    u.1.val = 1 ∧ Real u ∧ (ofMountain p.reduced).P u = some v ∧ ref v = p.root ∧
    Row.jump ((ofMountain p.reduced).height u) ((ofMountain p.reduced).height v) = K ∧
    z.1.val = 1 ∧ (ofMountain p.reduced).upper z = none ∧
    (ofMountain p.reduced).height z = Row.bump 1 K := by
  let n := build_normal_of_success p.reduced_build
  let x : Fin (ofMountain p.reduced).width := ⟨1,by change 1 < p.reduced.size;rw [p.reduced_size_eq];simp⟩
  have m := bottom_val p.reduced_build n x (v:=K+2) rfl
  obtain ⟨u,c,r,a,j⟩ := Public.climb n x rfl m K le_rfl
  obtain ⟨z,b⟩ := n.upper_exists u r (by omega)
  obtain ⟨v,e,h,d,_⟩ := n.upper_step u z r b
  have v0 : v.1.val = 0 := by
    have it : v.1.val < u.1.val := P_column_lt n.toOrdered e
    rw [c] at it; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ it)
  have vr := real_of_value_pos n.toOrdered (P_value n.toOrdered e).1
  obtain ⟨he,va,_⟩ := Public.zero_data n v0 vr
  refine ⟨u,v,z,congrArg Fin.val c,r,e,?_,by rw [he,j],congrArg Fin.val ((upper_spec b).1.trans c),?_,?_⟩
  · rw [(root_zero p (by omega)).1]; exact congrArg₂ Ref.mk v0 (Public.zero_index n v0 vr)
  · cases w : (ofMountain p.reduced).upper z with
    | none => rfl
    | some t =>
      have nz : Real z := by change 0 < z.2.val;rw [(upper_spec b).2];omega
      have s := n.upper_nontrivial _ _ nz w
      omega
  · rw [h,he,Row.B,j,Row.bump_eq_of_jump_le j.le]

theorem high_edge {i n : ℕ} (lt : i+1 < n) :
    Public.Edge (ofMountain (M p n)) K (2+i*2) ∧
    ∃ z : (ofMountain (M p n)).Node, z.1.val = (2+i*2)+1 ∧ (ofMountain (M p n)).upper z = none ∧
      (ofMountain (M p n)).height z = Row.bump 1 K := by
  obtain ⟨g⟩ := p.root_geometry ok
  obtain ⟨u,v,z,c,r,h,b,j,zc,t,zh⟩ := high_source p l
  have d : v.1.val = p.root.column := congrArg Ref.column b
  have a := Helpers.persists p ok lt
  obtain ⟨_,_,_,state,history⟩ := p.physicalBlock_step_history ok i
  have rt : p.root.column < u.1.val := by rw [at_zero p l,c];decide
  obtain ⟨cp⟩ := state.prior_effective_occurrence history ok rt u.1.isLt
  obtain ⟨ep,k⟩ := state.recorded_root_parent_exists history ok (p.physicalBlock_run ok i) h d u.1.isLt cp
  have raw := k.rawParent cp.keyNode_ref ep.keyNode_ref
  refine ⟨⟨a.mapNode cp.keyNode,a.mapNode ep.keyNode,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [a.mapNode_column,cp.keyNode_column,c,p.reduced_block_width,at_zero p l];simp;omega
  · rw [a.mapNode_column,show ep.keyNode.1.val = ep.reference.column from congrArg Ref.column ep.keyNode_ref,
        ep.reference_column,p.physicalBlock_size,Nat.add_sub_cancel,Splice.blockWidth,at_zero p l]
    simp
  · rw [← (normal p n).rawParent_eq_P (a.mapNode_real (cp.keyNode_real r)),a.mapNode_rawParent raw]
  · rw [a.mapNode_height,a.mapNode_height]
    exact (cp.raw_parent_jump ok
      (state.raw_invariants_of_start_run history ok (p.physicalBlock_run ok i)).1 h raw).trans j
  · have none := Public.zero_none (build_normal_of_success p.initial_build)
      ((congrArg Ref.column g.root_ref).trans (at_zero p l) : g.rootNode.1.val = 0)
    obtain ⟨w,e,_,_,_,top,_⟩ := p.blocks_parentless_highest_of_run ok (p.physicalBlock_run ok i) g none
    have eq : ep.keyNode = state.start_preserved.mapNode w := by
      apply Executable.ref_injective
      rw [ep.keyNode_ref,state.start_preserved.mapNode_ref]
      exact Except.ok.inj ((ep.below_of_at_badRoot ok (congrArg Ref.index b)).symm.trans e)
    rw [eq]; exact a.mapNode_upper_none (state.start_preserved.mapNode_upper_none top)
  · obtain ⟨top⟩ := state.prior_effective_occurrence history ok
      (show p.root.column < z.1.val by rw [at_zero p l,zc];decide) z.1.isLt
    refine ⟨a.mapNode top.keyNode,?_,a.mapNode_upper_none (top.top_upper_none ok t top.keyNode_ref),?_⟩
    · rw [a.mapNode_column,top.keyNode_column,zc,p.reduced_block_width,at_zero p l];simp;omega
    · have hi : p.lastTop.row ≤ (ofMountain p.reduced).height z := by
        rw [(root_zero p (by omega)).2,zh]; exact Row.bump_mono_exponent _ l
      rw [a.mapNode_height,top.keyNode_height,top.high_row ok hi,zh]

theorem entrance {i n : ℕ} (lt : i < n) :
    ∃ w : (ofMountain (M p n)).Node, w.1.val = 2+i*2 ∧ (ofMountain (M p n)).upper w = none ∧
      (ofMountain (M p n)).height w < Row.bump 1 1 := by
  obtain ⟨g⟩ := p.root_geometry ok
  have none := Public.zero_none (build_normal_of_success p.initial_build)
      ((congrArg Ref.column g.root_ref).trans (at_zero p l) : g.rootNode.1.val = 0)
  obtain ⟨w,_,c,_,_,top,_,h⟩ := p.blocks_parentless_highest_of_run ok (p.physicalBlock_run ok i) g none
  let a := Helpers.persists p ok lt
  refine ⟨a.mapNode w,?_,a.mapNode_upper_none top,?_⟩
  · rw [a.mapNode_column,c,p.physicalBlock_size,Nat.add_sub_cancel,Splice.blockWidth,at_zero p l];simp
  · rw [a.mapNode_height,← (root_zero p (by omega)).2];exact h

theorem odd_cost {i n : ℕ} (lt : i+1 < n) (x y : Fin (ofMountain (M p n)).width)
    (h : x.val = 2+i*2) (hy : y.val = 2+i*2+1)
    (a : Double.Ladder _ (bottom (normal p n) x)) :
    (ofMountain (M p n)).value (bottom (normal p n) y) = K + 2*(ofMountain (M p n)).value
      (bottom (normal p n) x) := by
  obtain ⟨edge,z,c,t,b⟩ := high_edge p l lt
  obtain ⟨w,e,u,v⟩ := entrance p l (Nat.lt_of_succ_lt lt)
  have cost := bottom_cost (K:=K) (p:=bottom (normal p n) x) (u:=bottom (normal p n) y) (normal p n)
    Nat.zero_lt_one a (by change Public.Edge _ K x.val;rw [h];exact edge)
    (by change y.val = x.val+1;omega) ((bottom_height _ _).trans (bottom_height _ _).symm)
    (Fin.ext (c.trans hy.symm)) t
  have q : 1 ≤ (ofMountain (M p n)).height w := by
    have rw' : Real w := by
      by_contra bad
      have zd : w.2.val = 0 := Nat.eq_zero_of_not_pos bad
      have lt' : w.2.val+1 < (ofMountain (M p n)).length w.1 := by rw [zd];exact (bottom (normal p n) w.1).2.isLt
      simp [upper,lt'] at u
    exact one_le_height (normal p n).toOrdered rw'
  have fixed := Row.bump_eq_of_jump_le ((Row.jump_le_of_lt_bump q v).trans l)
  have price := cost (by
    intro s sc st
    rw [tuniq st u (sc.trans (Fin.ext (h.trans e.symm))),b,fixed,Row.jump_comm,Row.jump_bump])
  omega

end R5PointWeak.Seam
