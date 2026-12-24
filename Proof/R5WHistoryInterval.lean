import R5WHistoryLayers

/-! Convexity at each level and the edge back to the host of an attached height. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WHistory
open R5WInternal R5WCode Encodable OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {j : Nat} {c : Col}

def lineCode (p : Line) (F : Forest) := stackCode (p ++ (enc F).columns)

theorem Context.visible (v : Context E π p F) (h : j < F.cols.length) :
    Visible E (lineCode p F) ⟨π,j⟩ := by
  intro i o r
  rw [lineCode,stack_cells,List.getD_eq_getElem?_getD,List.getElem?_map,v.read j i o r h.le];rfl

theorem Context.row (v : Context E π p F) (src : InL E) (h : j < F.cols.length) :
    CheckRow StdM (lineCode p F) (p.length+j) (get StdM (lineCode p F) (p.length+j)) := by
  have colAt := List.getElem?_eq_getElem h
  have eq := stack_get (v.look colAt)
  rw [lineCode,eq,← v.number]
  exact checkRow_std (v.visible h) src (v.current colAt) (by rw [v.number,← get_std];exact eq)

theorem Context.below (v : Context E π p F) (src : InL E) (h : j < F.cols.length)
    {r : Nat} (lt : r < p.length+j) :
    Below StdM (lineCode p F) (p.length+j) r ↔
      ∃ o, ColAddr.resolve 0 ⟨π,j⟩ r = some o ∧ Under E o ⟨π,j⟩ := by
  have e := List.getElem?_eq_getElem h
  rw [Below,lineCode,stack_get (v.look e),← v.number]
  exact ancestor_std (v.visible h) src (v.current e) (by rw [v.number];exact lt)

theorem Context.horizontal (v : Context E π p F) (src : InL E) (h : j < F.cols.length)
    {r : Nat} (lt : r < j) :
    Below StdM (lineCode p F) (p.length+j) (p.length+r) ↔
      (⟨π,j⟩ : ColAddr) ∈ blockCols E ⟨π,r⟩ := by
  have e : ColAddr.resolve 0 ⟨π,j⟩ (p.length+r) = some ⟨π,r⟩ :=
    (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,lt⟩,v.number r⟩
  have a := (Tree.mem_colAddrs_iff E _).mpr (Option.isSome_iff_exists.mpr
    ⟨_,v.current (List.getElem?_eq_getElem h)⟩)
  rw [v.below src h (by omega),block_mem,and_iff_right a]
  simp only [e,Option.some.injEq,exists_eq_left']

theorem Context.continuous (v : Context E π p F) (src : InL E) (h : j < F.cols.length) :
    Continuous StdM (lineCode p F) p.length (p.length+j) := by
  intro r hr gr mem i hi ri
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le gr
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show p.length ≤ i by omega)
  exact (v.horizontal src (show i < F.cols.length by omega) (by omega)).mpr
    (interval src ((v.horizontal src h (by omega)).mp mem) (by omega) (by omega))

theorem Context.host (v : Context E π p F) (src : InL E) (h : j < F.cols.length)
    (r : Nat) (hr : r < p.length) (e : p.length = StdM.S r) :
    Below StdM (lineCode p F) (p.length+j) r := by
  apply (v.below src h (by omega)).mpr
  change p.length = r+1 at e
  cases π using List.reverseRecOn with
  | nil => have d := v.size; simp [ColAddr.num,e] at d
  | append_singleton ρ z =>
    let u : EntryAddr := ⟨⟨ρ,z.1⟩,z.2⟩
    have t : u.col.num 0 = r := by
      have d : ColAddr.num 0 ⟨u.heightPath,0⟩ = r+1 := v.size.trans e
      rw [num_heightPath,Nat.add_zero] at d;exact Nat.succ.inj d
    have a := (Tree.mem_colAddrs_iff E _).mpr (Option.isSome_iff_exists.mpr
      ⟨_,v.current (List.getElem?_eq_getElem h)⟩)
    refine ⟨u.col,?_,height_row src u a⟩
    rw [← t];exact EntryAddr.resolve_host (e := u) (List.prefix_refl _)
end
end R5WHistory
