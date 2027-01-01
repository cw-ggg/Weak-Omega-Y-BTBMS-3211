import R5ZBTZoneReach

/-! 首分量给出实付下界。多分量不需要求每个余段有标准名字。 -/
set_option maxHeartbeats 1400000
namespace R5ZBTZone
open R5Z.BT BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open R5TriProbe (R)
open R5PointAnchor (L mixed)
variable {x a y : Cut}

theorem filled_le (cs : List Column) : Tree.node cs ≤ Tree.node (cs.map (R5Series.Figure.Gate.fill 1)) := by
  rw [board_le]
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [List.map_cons,R5Series.Figure.Gate.fill]
    split
    · next h => rw [h];exact le_of_lt (List.Lex.rel List.Lex.nil)
    exact List.cons_le_cons _ ih

theorem mounted_best (p : 0 < R x) : x.val.val ≤ best (mount x.val.val) := by
  obtain ⟨ds,e⟩ := start p
  have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  let F := shift 0 2 (.node ds)
  let cs := F.cols.map (R5Series.Figure.Gate.fill 1)
  have y : mount x.val.val = .node (doubleRoot :: bare 1 :: cs) := by
    unfold cs F;rw [mount,← i x.val.val,e,ker_shift_node,ker_shift_node];rfl
  rw [y]
  by_cases ne : cs = []
  · have z : ds = [] := by simpa [cs,F,ker_shift_node,Tree.cols] using ne
    rw [← i x.val.val,e,z];exact (best_le.mp (le_refl _)).1
  have bound : x.val.val ≤ material 2 (.node cs) := by
    rw [← i x.val.val,e]
    change rooted (Tree.node ds) ≤ rooted (removeBase 2 (.node cs))
    rw [rooted_le,← not_lt,← shift_lt_shift 0 2,not_lt]
    have l := filled_le F.cols
    rw [i] at l
    exact l.trans (remove_le.mp le_rfl)
  let d : Forest := .node (doubleRoot :: bare 1 :: cs)
  let m : Mark := ⟨[whole doubleRoot],bare 1,.node cs⟩
  have g : m ∈ visits (mu d+1) d := visit_iff.mpr ⟨[doubleRoot],_,_,rfl,.inr ⟨ne,rfl⟩⟩
  have k : m.pays = true := by
    apply (pays_iff _).mpr
    refine ⟨(1,.empty),rfl,Walk.next (i:=0) (v:=whole doubleRoot) rfl ?_ .done⟩
    have k : pos (priceRow 1 doubleRoot) [Tree.empty] = 1 := by
      change cursor ([Tree.empty,Tree.empty] : List Key) [Tree.empty] = 1
      simp [cursor]
    change respond 1 (whole doubleRoot) [Tree.empty] = _
    rw [respond,whole];dsimp only;rw [k];rfl
  exact bound.trans (best_ge g k)

theorem mounted_standard (p : 0 < R x) : Standard (mount x.val.val) := by
  intro a t;rw [mount_names p,List.mem_singleton] at t;exact ⟨x,t⟩

theorem mounted_reached (p : 0 < R x) (v : Supplied (mount x.val.val)) : Reached (mount x.val.val) := by
  rcases v.2 with ⟨_,_,t⟩|⟨a,h,w,e⟩
  · obtain ⟨a,_,l,k⟩ := supported_root p t
    apply Or.inr
    refine ⟨x.val.val,by rw [mount_names p];simp,?_⟩
    have k' : (support (mount x.val.val)) ≤ a.val.val := by
      have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
      rw [← i (support _),← i a.val.val,board_le];exact le_of_not_gt (k.map tokens).le
    exact k'.trans (le_of_not_gt (fun h => l.not_gt ((R5TriProbe.compare _ _).mpr h)))
  exact .inl (by rw [e,cap_support h w];exact ⟨w,le_rfl⟩)

theorem mounted_native (p : 0 < R x) (v : Supplied (mount x.val.val)) : Native (support (mount x.val.val)) := by
  rcases v.2 with ⟨_,_,t⟩|⟨a,h,w,e⟩
  case inr => exact ⟨a,by rw [e,cap_support h w]⟩
  obtain ⟨a,_,_,_,k⟩ := supported_root p t
  obtain ⟨b,h,_⟩ := prefix_cut (x:=a) k.symm
  refine ⟨b,?_⟩;rw [h];cases support (mount x.val.val);rfl

theorem mounted_supplied (v : R x < R mixed) : Supplied (mount x.val.val) := by
  obtain ⟨b,t,_⟩ := mount_admission v
  exact ⟨mount_double _,.inl ⟨L,b,t⟩⟩

theorem mounted_upper (p : 0 < R x) (v : Supplied (mount x.val.val)) : Upper (mount x.val.val) := by
  apply upper_of_bound v
  intro w k;rw [mount_names p,List.mem_singleton] at k;rw [k];exact mounted_best p

theorem whole_formula (p : 0 < R x) (v : Supplied (mount x.val.val)) : LeafFormula Occurs (mount x.val.val) :=
  formula v (mounted_native p v) (mounted_standard p) (mounted_upper p v) (mounted_reached p v)

theorem mounted_formula (p : 0 < R x) (v : R x < R mixed) : LeafFormula Occurs (mount x.val.val) :=
  whole_formula p (mounted_supplied v)
end R5ZBTZone
