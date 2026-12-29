import R5PointWeakDouble
import R5PointWeakLine

/-! 从末 9 的实际根与最上边界得到相邻的零次差分边。 -/
set_option autoImplicit false
namespace R5PointWeak.Nine
open OmegaY OmegaY.Expansion OmegaY.Canonical OmegaY.PTO OmegaY.Geometry OmegaY.Geometry.Frame
open R5PointWeak.Copy R5PointWeak.Double
open OmegaY.Expansion.Dynamics
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private abbrev Prep := Preparation (A 4) 9
private abbrev ok : 1 < 9 := by decide
private theorem get_root : (((data (X 4 9))[5]?).bind Array.back?).bind Cell.left = some ⟨4,3⟩ := by cbv
private theorem get_top : (((data (X 4 9))[5]?).bind Array.back?).map (fun c => c.row.toList) =
    some (Row.bump 1 1).toList := by cbv

private theorem specs (p : Prep) : p.root = ⟨4,3⟩ ∧ p.lastTop.row = Row.bump 1 1 := by
  have a : p.initial = data (X 4 9) := by
    unfold data X; rw [p.initial_build];rfl
  have u := p.initial_top
  rw [a] at u
  constructor
  · have h := congrArg (fun c : Option Cell => c.bind Cell.left) u
    exact Option.some.inj (p.top_left.symm.trans (h.symm.trans get_root))
  have h := congrArg (fun c : Option Cell => c.map (fun v => v.row.toList)) u
  exact Function.LeftInverse.injective (f:=Row.toList) (g:=Row.ofList) recover_row
    (Option.some.inj (h.symm.trans get_top))

private theorem root4 (p : Prep) : p.root.column = 4 := congrArg Ref.column (specs p).1
private theorem root_value : (cellAt (data (X 4 9)) ⟨4,3⟩).map Cell.value = .ok 1 := by cbv

private theorem absent (p : Prep) (g : RootGeometry p) : (ofMountain p.initial).P g.rootNode = none := by
  have a : p.initial = data (X 4 9) := by
    unfold data X;rw [p.initial_build];rfl
  have val : (ofMountain p.initial).value g.rootNode = 1 := by
    have h := root_value
    rw [← a,← (specs p).1,← g.root_ref,cellAt_of_frame_node] at h
    exact Except.ok.inj h
  cases h : (ofMountain p.initial).P g.rootNode with
  | none => rfl
  | some v =>
    obtain ⟨x,y⟩ := P_value (build_normal_of_success p.initial_build).toOrdered h
    omega

private def leftCol : Column := #[phantom,⟨1,4,some ⟨3,0⟩⟩,⟨2,2,some ⟨2,1⟩⟩,⟨3,1,some ⟨2,2⟩⟩]
private def rightCol : Column := #[phantom,⟨1,8,some ⟨4,0⟩⟩,⟨2,4,some ⟨4,1⟩⟩,
  ⟨3,2,some ⟨4,2⟩⟩,⟨4,1,some ⟨4,3⟩⟩]
private theorem col4 : (data (X 4 8))[4]? = some leftCol := by apply read_eq;cbv
private theorem col5 : (data (X 4 8))[5]? = some rightCol := by apply read_eq;cbv
private theorem old (p : Prep) : p.reduced = data (X 4 8) := by
  unfold data;rw [show build (X 4 8) = .ok p.reduced from p.reduced_build];rfl

private theorem up {F : Frame} {u v : F.Node} {i j : ℕ} (a : ref u = ⟨i,j⟩)
    (b : ref v = ⟨i,j+1⟩) : F.upper u = some v := by
  have c : u.1 = v.1 := Fin.ext ((congrArg Ref.column a).trans (congrArg Ref.column b).symm)
  have w : u.2.val = j := congrArg Ref.index a
  have z : v.2.val = j+1 := congrArg Ref.index b
  have l : u.2.val+1 < F.length u.1 := by rw [w,c,← z];exact v.2.isLt
  simp only [upper,l,↓reduceDIte,Option.some.injEq]
  apply Executable.ref_injective
  simp [ref,c,w,z]

private theorem terminal {F : Frame} (n : F.Normal) {u : F.Node} (r : Real u) (v : F.value u = 1) :
    F.upper u = none := by
  cases h : F.upper u with
  | none => rfl
  | some q => exact ((n.upper_nontrivial _ _ r h).ne v.symm).elim

private theorem src (p : Prep) :
    ∃ u v : (ofMountain p.reduced).Node, u.1.val = 5 ∧ Real u ∧
      (ofMountain p.reduced).P u = some v ∧ ref v = p.root ∧
      Row.jump ((ofMountain p.reduced).height u) ((ofMountain p.reduced).height v) = 0 ∧
      (ofMountain p.reduced).upper v = none := by
  have a : p.reduced[4]? = some leftCol := by rw [old,col4]
  have b : p.reduced[5]? = some rightCol := by rw [old,col5]
  obtain ⟨u,ru,cu⟩ := Canonical.frame_node_of_cellAt ((Canonical.cellAt_ok_iff (ref:=⟨5,3⟩)
    (cell:=⟨3,2,some ⟨4,2⟩⟩)).mpr ⟨_,b,rfl⟩)
  obtain ⟨v,rv,cv⟩ := Canonical.frame_node_of_cellAt ((Canonical.cellAt_ok_iff (ref:=⟨4,3⟩)
    (cell:=⟨3,1,some ⟨2,2⟩⟩)).mpr ⟨_,a,rfl⟩)
  obtain ⟨w,rw,cw⟩ := Canonical.frame_node_of_cellAt ((Canonical.cellAt_ok_iff (ref:=⟨5,4⟩)
    (cell:=⟨4,1,some ⟨4,3⟩⟩)).mpr ⟨_,b,rfl⟩)
  have r : Real u := by change 0 < u.2.val;rw [show u.2.val = 3 from congrArg Ref.index ru];decide
  have n := build_normal_of_success p.reduced_build
  refine ⟨u,v,congrArg Ref.column ru,r,?_,rv.trans (specs p).1.symm,?_,?_⟩
  · rw [← n.rawParent_eq_P r]
    exact rawParent_eq_of_upper_left (up ru rw) (by rw [cw,rv])
  · apply Row.jump_eq_zero.mpr
    unfold height; rw [cu,cv]
  · exact terminal n (real_of_value_pos n.toOrdered (by unfold value;rw [cv];exact Nat.zero_lt_one))
      (by unfold value;rw [cv])

private noncomputable abbrev out (p : Prep) (n : ℕ) := p.spliceMountain ok n
private theorem valid (p : Prep) (n : ℕ) : (ofMountain (out p n)).Normal :=
  expandDiagram_normal (build_success_legal p.initial_build) (p.expandDiagram_eq_spliceMountain_all ok n)
private theorem size (p : Prep) (n : ℕ) : (out p n).size = 5+n := by
  rw [out,p.spliceMountain_size,Splice.blockWidth,root4]
  change 5+n*1 = _;simp

private theorem use_raw {m m' : Mountain} (a : PreservesColumns m m') (n : (ofMountain m').Normal)
    {u v : (ofMountain m).Node} {i : ℕ} (r : Real u) (c : u.1.val = i+1) (d : v.1.val = i)
    (h : (ofMountain m).rawParent u = some v)
    (j : Row.jump ((ofMountain m).height u) ((ofMountain m).height v) = 0)
    (t : (ofMountain m).upper v = none) : Public.Edge (ofMountain m') 0 i := by
  refine ⟨a.mapNode u,a.mapNode v,(a.mapNode_column u).trans c,(a.mapNode_column v).trans d,
    ?_,?_,a.mapNode_upper_none t⟩
  · rw [← n.rawParent_eq_P (a.mapNode_real r),a.mapNode_rawParent h]
  · rw [a.mapNode_height,a.mapNode_height,j]

/-- 沿全复制历史搬运源列的顶端差分边，父端用无父最高边界确定。 -/
private theorem edge (p : Prep) {i n : ℕ} (lt : i < n) :
    Public.Edge (ofMountain (out p n)) 0 (4+i) := by
  obtain ⟨u,v,c,r,h,b,j,t⟩ := src p
  have d : v.1.val = p.root.column := congrArg Ref.column b
  have a := Helpers.persists p ok lt
  cases i with
  | zero =>
    rw [p.physicalBlock_zero] at a
    exact use_raw a (valid p n) r c (d.trans (root4 p))
      (((build_normal_of_success p.reduced_build).rawParent_eq_P r).trans h) j t
  | succ i =>
    obtain ⟨_,_,_,state,history⟩ := p.physicalBlock_step_history ok i
    have lt5 : p.root.column < u.1.val := by rw [root4,c];decide
    obtain ⟨cp⟩ := state.prior_effective_occurrence history ok lt5 u.1.isLt
    obtain ⟨ep,k⟩ := state.recorded_root_parent_exists history ok (p.physicalBlock_run ok i) h d u.1.isLt cp
    have raw := k.rawParent cp.keyNode_ref ep.keyNode_ref
    refine use_raw a (valid p n) (cp.keyNode_real r) ?_ ?_ raw ?_ ?_
    · rw [cp.keyNode_column,c,p.reduced_block_width,root4]
      simp [A];omega
    · rw [show ep.keyNode.1.val = ep.reference.column from congrArg Ref.column ep.keyNode_ref,
        ep.reference_column,p.physicalBlock_size,Nat.add_sub_cancel,Splice.blockWidth,root4]
      simp [A];omega
    · exact (cp.raw_parent_jump ok
        (state.raw_invariants_of_start_run history ok (p.physicalBlock_run ok i)).1 h raw).trans j
    · obtain ⟨g⟩ := p.root_geometry ok
      obtain ⟨w,e,_,_,_,top,_⟩ := p.blocks_parentless_highest_of_run ok
        (p.physicalBlock_run ok i) g (absent p g)
      have eq : ep.keyNode = state.start_preserved.mapNode w := by
        apply Executable.ref_injective
        rw [ep.keyNode_ref,state.start_preserved.mapNode_ref]
        exact Except.ok.inj ((ep.below_of_at_badRoot ok (congrArg Ref.index b)).symm.trans e)
      rw [eq]
      exact state.start_preserved.mapNode_upper_none top

private theorem low (p : Prep) {i n : ℕ} (lt : i < n)
    (y : Fin (ofMountain (out p n)).width) (hy : y.val = 5+i) : Low (ofMountain (out p n)) y := by
  obtain ⟨g⟩ := p.root_geometry ok
  obtain ⟨w,_,c,r,_,t,_,h⟩ := p.blocks_parentless_highest_of_run ok
    (p.physicalBlock_run ok i) g (absent p g)
  have a := Helpers.persists p ok lt
  have col : (a.mapNode w).1 = y := by
    apply Fin.ext
    rw [a.mapNode_column,c,p.physicalBlock_size,Nat.add_sub_cancel,Splice.blockWidth,root4,hy]
    simp [A]
  have top := a.mapNode_upper_none t
  rw [(specs p).2] at h
  have hi : (ofMountain (out p n)).height (a.mapNode w) < Row.bump 1 1 :=
    (a.mapNode_height w).trans_lt h
  intro v hv
  have below : Below (ofMountain (out p n)) (Row.bump (max ((ofMountain (out p n)).height v)
      ((ofMountain (out p n)).height (a.mapNode w))) 0) (a.mapNode w) :=
    ⟨a.mapNode_real r,(le_max_right _ _).trans_lt (Row.lt_bump _ _),by intro z hz;rw [top] at hz;contradiction⟩
  exact (below.maximal (valid p n).toOrdered (hv.trans col.symm)
    ((le_max_left _ _).trans_lt (Row.lt_bump _ _))).trans_lt hi

private theorem start (p : Prep) {n : ℕ} (hn : 0 < n)
    (x : Fin (ofMountain (out p n)).width) (hx : x.val = 4) :
    Ladder (ofMountain (out p n)) (bottom (valid p n) x) ∧
    (ofMountain (out p n)).value (bottom (valid p n) x) = 4 := by
  have a := Helpers.persists p ok hn
  rw [p.physicalBlock_zero] at a
  have rd : (out p n)[4]? = some leftCol := a.column_read (by rw [old,col4])
  obtain ⟨u,ru,cu⟩ := Canonical.frame_node_of_cellAt ((Canonical.cellAt_ok_iff (ref:=⟨4,1⟩)
    (cell:=⟨1,4,some ⟨3,0⟩⟩)).mpr ⟨_,rd,rfl⟩)
  obtain ⟨v,rv,cv⟩ := Canonical.frame_node_of_cellAt ((Canonical.cellAt_ok_iff (ref:=⟨4,2⟩)
    (cell:=⟨2,2,some ⟨2,1⟩⟩)).mpr ⟨_,rd,rfl⟩)
  obtain ⟨w,rw,cw⟩ := Canonical.frame_node_of_cellAt ((Canonical.cellAt_ok_iff (ref:=⟨4,3⟩)
    (cell:=⟨3,1,some ⟨2,2⟩⟩)).mpr ⟨_,rd,rfl⟩)
  have f : bottom (valid p n) x = u := by
    apply Executable.ref_injective
    rw [ru];simp [ref,bottom,hx]
  have b : (2:Row) = Row.bump 1 0 := Function.LeftInverse.injective
    (f:=Row.toList) (g:=Row.ofList) recover_row (by cbv)
  have c : (3:Row) = Row.bump 2 0 := Function.LeftInverse.injective
    (f:=Row.toList) (g:=Row.ofList) recover_row (by cbv)
  rw [f]
  refine ⟨.step (up ru rv) ?_ ?_ (.step (up rv rw) ?_ ?_ (.top ?_)),?_⟩
  · unfold height;rw [cu,cv];exact b
  · unfold value;rw [cu,cv];rfl
  · unfold height;rw [cv,cw];exact c
  · unfold value;rw [cv,cw];rfl
  · apply terminal (valid p n)
    · apply real_of_value_pos (valid p n).toOrdered
      unfold value;rw [cw];exact Nat.zero_lt_one
    · unfold value;rw [cw]
  · unfold value;rw [cu]

private theorem ladder (p : Prep) {i n : ℕ} (lt : i ≤ n) (hn : 0 < n)
    (x : Fin (ofMountain (out p n)).width) (hx : x.val = 4+i) :
    Ladder (ofMountain (out p n)) (bottom (valid p n) x) ∧
    (ofMountain (out p n)).value (bottom (valid p n) x) = 4*2^i := by
  induction i generalizing x with
  | zero => exact start p hn x hx
  | succ i ih =>
    let y : Fin (ofMountain (out p n)).width := ⟨4+i,by change 4+i < (out p n).size;rw [size];omega⟩
    obtain ⟨g,w⟩ := ih (by omega) y rfl
    obtain ⟨a,b⟩ := double (p:=bottom (valid p n) y) (u:=bottom (valid p n) x) (valid p n)
      Nat.zero_lt_one g (edge p (i:=i) lt) hx ((bottom_height _ _).trans (bottom_height _ _).symm)
      (low p lt x (by omega))
    rw [w] at b
    exact ⟨a,by rw [b,pow_succ,Nat.mul_comm 2,Nat.mul_assoc]⟩

private theorem at_bottom {m : Mountain} (h : (ofMountain m).Normal) (x : Fin (ofMountain m).width) :
    (Expansion.bottomValues m)[x.val]? = some ((ofMountain m).value (bottom h x)) := by
  obtain ⟨c,a,b⟩ := Canonical.cellAt_ok_iff.mp (cellAt_of_frame_node m (bottom h x))
  change m[x.val]? = some c at a
  change c[1]? = _ at b
  rw [Expansion.bottomValues,List.getElem?_map,Array.getElem?_toList,a,Option.map_some,b]
  rfl

private theorem digits (p : Prep) (n : ℕ) : Expansion.bottomValues (out p n) =
    A 4 ++ (List.range n).map (fun i => 8*2^i) := by
  have init : A 4 <+: Expansion.bottomValues (out p n) := by
    have h := p.expandDiagram_eq_spliceMountain_all ok n
    have g := build_success_legal p.initial_build
    obtain ⟨_,e,t⟩ := expandDiagram_total g n
    obtain rfl := Except.ok.inj (e.symm.trans h)
    have f : expand (A 4 ++ [9]) n = .ok (Expansion.bottomValues (out p n)) := by
      unfold expand;rw [h];exact valuesOf_eq_bottomValues t
    exact expand_prefix g (Nat.zero_le n) (show expand (A 4 ++ [9]) 0 = .ok (A 4) from expand_zero g) f
  obtain ⟨tail,t⟩ := init
  have len : tail.length = n := by
    have w := bottomValues_length (out p n)
    rw [← t,List.length_append,size] at w
    change 5+tail.length = _ at w
    omega
  rw [← t]
  apply congrArg (List.append (A 4))
  apply List.ext_getElem?
  intro i
  rcases lt_or_ge i n with l|l
  · let x : Fin (ofMountain (out p n)).width := ⟨5+i,by change 5+i < (out p n).size;rw [size];omega⟩
    have b := at_bottom (valid p n) x
    rw [← t,(ladder p (i:=i+1) l (by omega) x (by change 5+i = _;omega)).2] at b
    change (A 4 ++ tail)[5+i]? = _ at b
    rw [List.getElem?_append_right (by change 5 ≤ _;omega),show 5+i-(A 4).length = i by change 5+i-5 = _;omega] at b
    rw [b,List.getElem?_map,List.getElem?_range l,Option.map_some,pow_succ',← Nat.mul_assoc]
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [l])]

theorem expand9 (n : ℕ) : expand (X 4 9) n = .ok (A 4 ++ (List.range n).map fun i => 8*2^i) := by
  obtain ⟨p⟩ := preparation_total [4,2,6,4] 9 (by simp) ok
  have h : expandDiagram (X 4 9) n = .ok (out p n) := p.expandDiagram_eq_spliceMountain_all ok n
  have g : Legal (X 4 9) := build_success_legal p.initial_build
  obtain ⟨_,e,t⟩ := expandDiagram_total g n
  obtain rfl := Except.ok.inj (e.symm.trans h)
  unfold expand;rw [h]
  exact (valuesOf_eq_bottomValues t).trans (congrArg Except.ok (digits p n))


/-- 相邻两列的节点数包含虚节点和顶点，其余各行的数值父都指向相邻前列同一行。 -/
def Rows (F : Frame) (i : ℕ) : Prop :=
  ∃ x y : Fin F.width, x.val = 4+i ∧ y.val = 5+i ∧ F.length x = i+4 ∧ F.length y = i+5 ∧
    ∀ j : ℕ, j < i+3 → ∃ u v : F.Node, ref u = ⟨5+i,j+1⟩ ∧ ref v = ⟨4+i,j+1⟩ ∧
      F.P u = some v ∧ F.height u = F.height v ∧ F.height u = (fun a => Row.bump a 0)^[j] 1

private theorem rows_block (p : Prep) {i n : ℕ} (l : i < n) : Rows (ofMountain (out p n)) i := by
  let F := ofMountain (out p n)
  let x : Fin F.width := ⟨4+i,by change 4+i < (out p n).size;rw [size];omega⟩
  let y : Fin F.width := ⟨5+i,by change 5+i < (out p n).size;rw [size];omega⟩
  obtain ⟨a,va⟩ := ladder p l.le (by omega) x rfl
  obtain ⟨b,vb⟩ := ladder p (i:=i+1) l (by omega) y (by change 5+i = _;omega)
  let norm := valid p n
  have xlen : F.length x = i+4 := by
    have h := a.length (p:=bottom norm x) norm Nat.zero_lt_one (i:=i+2) (by rw [va,pow_add,Nat.mul_comm];rfl)
    change F.length x = 1+(i+2)+1 at h;omega
  have ylen : F.length y = i+5 := by
    have h := b.length (p:=bottom norm y) norm Nat.zero_lt_one (i:=i+1+2) (by rw [vb,pow_add _ (i+1),Nat.mul_comm];rfl)
    change F.length y = 1+(i+1+2)+1 at h;omega
  refine ⟨x,y,rfl,rfl,xlen,ylen,?_⟩
  intro j hj
  let u : F.Node := ⟨y,⟨j+1,by omega⟩⟩
  let v : F.Node := ⟨x,⟨j+1,by omega⟩⟩
  have h : F.height u = (fun r => Row.bump r 0)^[j] 1 := by
    rw [b.at_index (v:=u) rfl (by exact Nat.succ_le_succ (Nat.zero_le j)),bottom_height];rfl
  have eq : F.height u = F.height v := by
    rw [h,a.at_index (v:=v) rfl (by exact Nat.succ_le_succ (Nat.zero_le j)),bottom_height];rfl
  exact ⟨u,v,rfl,rfl,adjacent norm (Nat.succ_pos j) (edge p l) (by change 5+i = 4+i+1;omega) eq,eq,h⟩

/-- 第 i 个追加列恰有 i+3 条父边，逐条指向紧邻前列。 -/
theorem rows {i n : ℕ} (l : i < n) :
    Rows (ofMountain (diagram (child (x4 9 (by decide)) n).val)) i := by
  obtain ⟨p⟩ := preparation_total [4,2,6,4] 9 (by simp) ok
  have r := next_diagram_run (x4 9 (by decide)).val n
  rw [x4_values] at r
  have e : diagram (child (x4 9 (by decide)) n).val = out p n :=
    Except.ok.inj (r.symm.trans (p.expandDiagram_eq_spliceMountain_all ok n))
  rw [e]
  exact rows_block p l

end R5PointWeak.Nine
