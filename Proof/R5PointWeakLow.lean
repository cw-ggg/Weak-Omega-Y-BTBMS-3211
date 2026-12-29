import R5PointWeakPeak

/-! 物理标记与有效标记给出的两条实边。 -/
set_option autoImplicit false
namespace R5PointWeak.Seam
open OmegaY OmegaY.PTO OmegaY.Geometry OmegaY.Geometry.Frame OmegaY.Expansion OmegaY.Canonical
set_option maxHeartbeats 1800000

variable {K : ℕ} (p : Prep (K+2)) (l : 1 ≤ K)
include l

theorem low_source : ∃ u v : (ofMountain p.reduced).Node,
    u.1.val = 2 ∧ Real u ∧ (ofMountain p.reduced).P u = some v ∧ ref v = p.root ∧
    (ofMountain p.reduced).height u = 1 ∧ (ofMountain p.reduced).height v = 1 ∧
    BucketMem p.marked u.1.val (ref u) := by
  let n := build_normal_of_success p.reduced_build
  let x : Fin (ofMountain p.reduced).width := ⟨2,by change 2 < p.reduced.size;rw [p.reduced_size_eq];simp⟩
  obtain ⟨v,h,c,hv,vv,_⟩ := tail_edge (k:=K+2) (t:=2) (by omega) (by decide) p.reduced_build n (x:=x) rfl
  have rv := real_of_value_pos n.toOrdered (P_value n.toOrdered h).1
  have b : ref v = p.root := by
    rw [(root_zero p (by omega)).1]; exact congrArg₂ Ref.mk c (Public.zero_index n c rv)
  have markers' : markers p.reduced (ref v) = .ok p.marked := b.symm ▸ p.markers_built
  refine ⟨bottom n x,v,rfl,Nat.zero_lt_one,h,b,bottom_height n _,hv,?_⟩
  exact (build_markers_real_member_iff_parentPath p.reduced_build markers'
    (show Real (bottom n x) from Nat.zero_lt_one)).mpr
    ⟨by change v.1.val < 2;omega,v,rv,rfl,le_rfl,.cons h (.refl _),(bottom_height n _).trans hv.symm⟩

omit l in
private theorem physical_raw {block : ℕ} {start result : Mountain} {refs : List Ref}
    {source parent : (ofMountain p.reduced).Node}
    (copy : EffectiveCopyOccurrence p block start refs source result)
    (physical : PhysicalMarkerRead copy)
    (hParent : (ofMountain p.reduced).P source = some parent)
    (hMarked : BucketMem p.marked source.1.val (ref source))
    (hSameRows : (ofMountain p.reduced).height source = (ofMountain p.reduced).height parent)
    (hRight : parent.1.val = p.root.column) :
    ∃ low : (ofMountain result).Node, low.1.val = p.root.column + block * (p.reduced.size-1-p.root.column) ∧
      (ofMountain result).height low = (ofMountain p.reduced).height source ∧
      RawRefEdge result physical.outputRef (ref low) := by
  -- 复用 ActualPhysicalMarkerSearch 中物理标记的执行，在原根列直接读取低点。
  let F := Frame.ofMountain p.reduced
  let d := copy.data
  let md := d.marker_data (Frame.ref source) hMarked
  have hNormal := build_normal_of_success p.reduced_build
  have hReal := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered hParent).1.trans (Frame.P_value hNormal.toOrdered hParent).2)
  have hSources : p.reduced[source.1.val]? = some d.sources :=
    (copy.state.base_ambient source.1.val source.1.isLt).symm.trans d.source_column
  have hCurrent : md.current = F.cell source := Option.some.inj
    (md.current_at.symm.trans copy.read.source_at)
  obtain ⟨sourceUpper, hSourceUpper⟩ := hNormal.upper_of_parent hParent
  have hUpperAt : d.sources[source.2.val + 1]? = some (F.cell sourceUpper) := by
    have hRead := d.frame_source_read hSources (congrArg Fin.val (Frame.upper_spec hSourceUpper).1)
    simpa only [(Frame.upper_spec hSourceUpper).2] using hRead
  have hUpperCell : md.upper = F.cell sourceUpper := Option.some.inj (md.upper_at.symm.trans hUpperAt)
  obtain ⟨actualParent, hActualParent, hB, _, hStored⟩ := hNormal.upper_step source sourceUpper hReal hSourceUpper
  have he : actualParent = parent := Option.some.inj (hActualParent.symm.trans hParent)
  subst actualParent
  have hSourceParent : md.sourceParent = Frame.ref parent := Option.some.inj
    (md.upper_left.symm.trans (by simpa only [hUpperCell] using hStored))
  have hSourceUpperRow : md.upper.row = Row.bump md.current.row 0 := by
    rw [hUpperCell, hCurrent]
    change F.height sourceUpper = Row.bump (F.height source) 0
    change F.height sourceUpper = Row.B (F.height source) (F.height parent) at hB
    have hSame : F.height source = F.height parent := hSameRows
    simpa only [← hSame, Row.B_self] using hB
  have hRoot : p.root.column ≤ md.sourceParent.column := by
    rw [hSourceParent]
    exact hRight.ge
  obtain ⟨hNoPremature, hPP, hPL⟩ := copy.state.column_data_parent_inputs ok source.1.isLt d
  obtain ⟨lowIndex, lowCell, hLow, hLowRow⟩ := hPL (Frame.ref source) hMarked
  have hPhysicalRow : physical.cell.row = md.current.row :=
    physical.source_row.trans (congrArg Cell.row hCurrent).symm
  obtain ⟨upper, hUpperRead, hUpperRow, hUpperLeft⟩ := d.physical_marker_upper
    hPP hPL hNoPremature copy.read.copy_run hMarked hSourceUpperRow hRoot hLow hLowRow
    physical.output_at hPhysicalRow
  let lowRef : Ref := ⟨md.sourceParent.column + block * (p.reduced.size - 1 - p.root.column), lowIndex⟩
  have hLowRead : Canonical.cellAt copy.before lowRef = .ok lowCell :=
    cellAt_ok_iff.mpr ⟨md.parentNodes, md.parent_nodes, hLow⟩
  have hLowBound : lowRef.column < copy.before.size := (Array.getElem?_eq_some_iff.mp md.parent_nodes).1
  have hPreserve : PreservesColumns copy.before result :=
    (PreservesColumns.push copy.before copy.column).trans copy.preserved
  have hLowResult : Canonical.cellAt result lowRef = .ok lowCell := (hPreserve.cellAt hLowBound).trans hLowRead
  obtain ⟨actualLow, hLowRef, hLowCell⟩ := Canonical.frame_node_of_cellAt hLowResult
  have hActualUpper : Canonical.cellAt result
      ⟨physical.outputRef.column, physical.outputRef.index + 1⟩ = .ok upper := by
    exact (copy.preserved.cellAt
      (ref := ⟨physical.outputRef.column, physical.outputRef.index + 1⟩)
      (by simp [PhysicalMarkerRead.outputRef])).trans
      (cellAt_ok_iff.mpr ⟨copy.column, by simp [PhysicalMarkerRead.outputRef], hUpperRead⟩)
  refine ⟨actualLow,?_,?_,?_⟩
  · rw [show actualLow.1.val = lowRef.column from congrArg Ref.column hLowRef]
    unfold lowRef;rw [hSourceParent,← hRight];rfl
  · unfold Frame.height;rw [hLowCell,hLowRow,hCurrent]
  · rw [hLowRef]
    exact ⟨physical.cell,upper,lowCell,physical.output_read,hActualUpper,hUpperLeft,hLowResult⟩

theorem low_edges {i n : ℕ} (lt : i+1 < n) :
    ∃ a b u v : (ofMountain (M p n)).Node,
      a.1.val = 2+(i+1)*2 ∧ b.1.val = 2+i*2 ∧ (ofMountain (M p n)).P a = some b ∧
      (ofMountain (M p n)).height a = 1 ∧ (ofMountain (M p n)).height b = 1 ∧
      u.1.val = 2+(i+1)*2 ∧ v.1.val = 2+i*2 ∧ (ofMountain (M p n)).P u = some v ∧
      (ofMountain (M p n)).height u = (ofMountain (M p n)).height v ∧
      (ofMountain (M p n)).upper v = none := by
  obtain ⟨g⟩ := p.root_geometry ok
  obtain ⟨u,v,c,r,h,b,hu,hv,marks⟩ := low_source p l
  have d : v.1.val = p.root.column := congrArg Ref.column b
  have a := Helpers.persists p ok lt
  obtain ⟨_,_,_,state,history⟩ := p.physicalBlock_step_history ok i
  have rt : p.root.column < u.1.val := by rw [at_zero p l,c];decide
  obtain ⟨cp⟩ := state.prior_effective_occurrence history ok rt u.1.isLt
  obtain ⟨ep,k⟩ := state.recorded_root_parent_exists history ok (p.physicalBlock_run ok i) h d u.1.isLt cp
  have raw := k.rawParent cp.keyNode_ref ep.keyNode_ref
  obtain ⟨physical⟩ := cp.physical_marker_read marks
  obtain ⟨s,cs,hs,q⟩ := physical_raw p cp physical h marks (hu.trans hv.symm) d
  obtain ⟨y,ry,cy⟩ := Canonical.frame_node_of_cellAt physical.output_read
  refine ⟨a.mapNode y,a.mapNode s,a.mapNode cp.keyNode,a.mapNode ep.keyNode,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [a.mapNode_column,show y.1.val = physical.outputRef.column from congrArg Ref.column ry,
      physical.source_column,c,p.reduced_block_width,at_zero p l];simp
  · rw [a.mapNode_column,cs,p.reduced_block_width,at_zero p l];simp;omega
  · rw [← (normal p n).rawParent_eq_P (a.mapNode_real (physical.frame_real r ry)),
      a.mapNode_rawParent (q.rawParent ry rfl)]
  · rw [a.mapNode_height]; unfold height;rw [cy];exact physical.source_row.trans hu
  · rw [a.mapNode_height,hs,hu]
  · rw [a.mapNode_column,cp.keyNode_column,c,p.reduced_block_width,at_zero p l];simp
  · rw [a.mapNode_column,show ep.keyNode.1.val = ep.reference.column from congrArg Ref.column ep.keyNode_ref,
        ep.reference_column,p.physicalBlock_size,Nat.add_sub_cancel,Splice.blockWidth,at_zero p l]
    simp
  · rw [← (normal p n).rawParent_eq_P (a.mapNode_real (cp.keyNode_real r)),a.mapNode_rawParent raw]
  · rw [a.mapNode_height,a.mapNode_height,← Row.jump_eq_zero,
      cp.raw_parent_jump ok (state.raw_invariants_of_start_run history ok (p.physicalBlock_run ok i)).1 h raw,
      hu,hv,Row.jump_self]
  · have none := Public.zero_none (build_normal_of_success p.initial_build)
      ((congrArg Ref.column g.root_ref).trans (at_zero p l) : g.rootNode.1.val = 0)
    obtain ⟨w,e,_,_,_,top,_⟩ := p.blocks_parentless_highest_of_run ok (p.physicalBlock_run ok i) g none
    have eq : ep.keyNode = state.start_preserved.mapNode w := by
      apply Executable.ref_injective
      rw [ep.keyNode_ref,state.start_preserved.mapNode_ref]
      exact Except.ok.inj ((ep.below_of_at_badRoot ok (congrArg Ref.index b)).symm.trans e)
    rw [eq]; exact a.mapNode_upper_none (state.start_preserved.mapNode_upper_none top)

end R5PointWeak.Seam
