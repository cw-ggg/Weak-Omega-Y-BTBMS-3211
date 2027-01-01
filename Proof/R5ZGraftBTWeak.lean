import R5ZGraftBTPut

/-! 先接独立森林，再把外层空根填成单裸。重装值与原生值逐地址对照。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}
open R5TriProbe (R)
abbrev appendV (F v : Forest) := add F (paintAll (width F) 2 v.cols)

theorem plus_valid (s : Strong x.val.val) (l : y.val.val < x.val.val) :
    InL (R5Global.plus x.val.val y.val.val) := by
  obtain ⟨z,g⟩ := R5Global.Ordinary.clean_room ((strong_raw _).mp s).1
  have t := (R5TriProbe.compare _ _).mpr l
  have b : R x ≤ R z := by
    rw [g.rank];exact le_mul_of_one_le_right bot_le (Order.one_le_iff_ne_zero.mpr Ordinal.omega0_ne_zero)
  obtain ⟨a,e,_⟩ := g.add (t.trans_le b)
  rw [← e];exact std_inL a.val.property

theorem framed (h : 2 < width F) (v : Forest) : Frame (appendV F v) (outer (width F)) 2 v := by
  rw [R5ZBTMaterial.Frame,outer_num];refine ⟨h,?_⟩
  change segment 2 (List.drop F.cols.length (F.cols ++ _)) = _
  rw [List.drop_left,paint_segment h]

theorem plus_col (F v : Forest) (a : ColAddr) : (R5Global.plus F v).colAt (spot F a) =
    (v.colAt a).map (raiseCol (width F)) := by
  rw [R5Global.plus,← add,right_col,node_cols,shift,Tree.colAt,ker_forestAt_map,Tree.colAt]
  cases v.forestAt a.path <;> simp [ker_map_cols,raiseCol,push,R5ZTreeBT.width]

theorem paint_col (F v : Forest) (a : ColAddr) : (appendV F v).colAt (spot F a) =
    (v.colAt a).map (fun b => if a.path = [] then paint (width F) 2 b else raiseCol (width F) b) := by
  rw [appendV,right_col]
  obtain ⟨π,j⟩ := a
  cases π with
  | nil => exact List.getElem?_map
  | cons x π =>
    obtain ⟨i,k⟩ := x
    rw [Tree.colAt,ker_forestAt_cons,Tree.cols,paintAll,List.getElem?_map,Tree.colAt,ker_forestAt_cons]
    cases v.cols[i]? with
    | none => rfl
    | some b => cases b with
      | nil => cases k with
        | zero => cases π with
          | nil => rfl
          | cons y π => obtain ⟨_,_⟩ := y;rfl
        | succ => rfl
      | cons e b =>
        rw [Option.map_some,paint_ne (List.cons_ne_nil _ _),Option.bind_some,Option.bind_some,
          raiseCol,treeMapCol_eq_map,List.getElem?_map]
        cases (e::b)[k]? with
        | none => rfl
        | some =>
          rw [Option.map_some,Option.bind_some,Option.bind_some,ker_forestAt_map]
          simp only [Option.bind_map]
          cases Tree.forestAt _ π <;> simp [ker_map_cols]

theorem weak_change (s : Strong x.val.val) (t : 2 < width x.val.val) (l : y.val.val < x.val.val) :
    Change (R5Global.plus x.val.val y.val.val) (appendV x.val.val y.val.val) := by
  refine ⟨plus_valid s l,?_⟩
  intro c
  rcases side x.val.val c with l|⟨a,rfl⟩
  · left;rw [appendV,left_col l,R5Global.plus,← add,left_col l]
  rw [Edit,paint_col,plus_col]
  cases y.val.val.colAt a with
  | none => exact .inl rfl
  | some b =>
    by_cases h : a.path = []
    · rw [Option.map_some,if_pos h]
      cases b with
      | nil =>
        obtain ⟨π,i⟩ := a;change π = [] at h;subst π
        exact .inr ⟨rfl,t.trans_le (Nat.le_add_right _ _),.inl ⟨rfl,rfl⟩⟩
      | cons => rw [paint_ne (List.cons_ne_nil _ _)];exact .inl rfl
    exact .inl (by rw [Option.map_some,if_neg h];rfl)

theorem weak_stripe (st : Stripe F 2) (t : 2 < width F) (v : Forest) : Stripe (appendV F v) 2 := by
  apply new_stripe st;intro c m;obtain ⟨b,_,rfl⟩ := List.mem_map.mp m;exact paint_high t _

theorem weak_valid (s : Strong x.val.val) (t : 2 < width x.val.val) (l : y.val.val < x.val.val)
    (st : Stripe x.val.val 2) : InL (appendV x.val.val y.val.val) := by
  apply (weak_change s t l).legal (weak_stripe st t _) (fun _ k => by rw [left_col k,R5Global.plus,← add,left_col k])
  intro a q r _
  rw [parents,plus_col] at r
  cases h : y.val.val.colAt a with
  | none => rw [h] at r;contradiction
  | some b =>
    rw [h,Option.map_some,Option.getD_some,List.getElem?_map] at r
    obtain ⟨e,m,rfl⟩ := Option.map_eq_some_iff.mp r
    exact t.trans_le (raised_high _ _ _ (List.mem_of_getElem? m))

theorem weak_mem (F v : Forest) (a : ColAddr) : spot F a ∈ (appendV F v).colAddrs ↔ a ∈ v.colAddrs := by
  rw [Tree.mem_colAddrs_iff,paint_col,Option.isSome_map,Tree.mem_colAddrs_iff]

theorem weak_follow (t : 2 < width F) (ok : InL (appendV F v)) (m : a ∈ v.colAddrs) :
    follow (appendV F v) (spot F a) = paintAll (width F) 2 (follow v a) := by
  have y := (framed t v).follow_eq ok m
  rw [outer_num] at y
  suffices ∀ b ∈ follow (appendV F v) (spot F a), stays 2 b = true by
    change segment 2 (follow _ (spot F a)) = _ at y
    rwa [complete this] at y
  intro b mb
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mb
  rw [follow,List.getElem?_drop] at h
  let z : ColAddr := ⟨a.path,a.col+1+i⟩
  have eq : spot F z = ⟨(spot F a).path,(spot F a).col+1+i⟩ := by
    obtain ⟨π,j⟩ := a;cases π <;> simp [spot,underCol,z,Nat.add_assoc]
  have g : (appendV F v).colAt (spot F z) = some b := by
    rw [eq,Tree.colAt]
    cases e : (appendV F v).forestAt (spot F a).path with
    | none => rw [e] at h;simp [Tree.empty,Tree.cols] at h
    | some => rw [e] at h;exact h
  have sub := (weak_mem _ _ _).mp ((Tree.mem_colAddrs_iff _ _).mpr (by rw [g];rfl))
  have k := (framed t v).raw ok sub
  rw [outer_num,R5Z.Phys.raw,g,Option.getD_some] at k
  rw [k];exact paint_high t _
end R5ZGraftBT
