import R5ZTreeBTNorm
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

namespace Site
open R5ZBTAdmit
variable {x y : Cut} {o z a b : ColAddr} {A F G : Forest} {i k q j : ℕ} {W : List Key}
variable (u : Site x z p d)

abbrev inc (z : ColAddr) := shiftVal 1 (z.num 0-1)
abbrev loc (z a : ColAddr) := underCol z a

theorem first_root (h : DoubleBlock d) : d.colAt (outer 0) = some doubleRoot := by
  obtain ⟨cs,e⟩ := h.start;change d.cols[0]? = _;rw [e];rfl

theorem first_entry (h : DoubleBlock d) (g : d.entryAt ⟨a,i⟩ = some (q,F)) (t : a.num 0 = 0) :
    q = 0 ∧ F = .empty := by
  rw [zero_addr t,Tree.entryAt,first_root h,Option.bind_some] at g
  have k := List.mem_of_getElem? g
  simpa [doubleRoot,lowRoot] using k

theorem root_loc (z : ColAddr) : loc z (outer 0) = z := by simp [loc,underCol]

theorem inc_mono (z : ColAddr) : StrictMono (inc z) := ker_shiftVal_strictMono _ _

include u

theorem num_eq (a : ColAddr) : (loc z a).num 0 = inc z (a.num 0+1) := by
  have := u.lt;rw [loc,num,inc,shiftVal,if_pos (by omega)];omega

theorem follow_root : segment (z.num 0) (follow x.val.val z) = d.cols.tail.map (Tree.mapCol (inc z)) := by
  have f := u.body
  rw [R5Z.Phys.body,rem,ker_shift_node] at f;exact Tree.node.inj f

theorem outer_col (t : d.cols[i+1]? = some c) :
    x.val.val.colAt (loc z (outer (i+1))) = some (Tree.mapCol (inc z) c) := by
  have a : (segment (z.num 0) (follow x.val.val z))[i]? = some (Tree.mapCol (inc z) c) := by
    rw [u.follow_root,List.getElem?_map,List.getElem?_tail,t];rfl
  obtain ⟨ts,b⟩ := List.takeWhile_prefix (stays (z.num 0)) (l:=follow x.val.val z)
  unfold segment at a
  have k : (follow x.val.val z)[i]? = some (Tree.mapCol (inc z) c) := by
    rw [← b,List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1];exact a
  rw [follow,List.getElem?_drop,show z.col+1+i=z.col+(i+1) by omega] at k
  change (x.val.val.forestAt z.path).bind (fun f => f.cols[z.col+(i+1)]?) = _
  cases e : x.val.val.forestAt z.path with
  | none => rw [e] at k;simp [Tree.empty,Tree.cols] at k
  | some => rw [e] at k;exact k

theorem deep (h : d.colAt a = some c) (ne : a.path ≠ []) :
    x.val.val.forestAt (loc z a).path = (d.forestAt a.path).map (Tree.map (inc z)) := by
  obtain ⟨π,k⟩ := a
  cases π with
  | nil => contradiction
  | cons v π =>
    obtain ⟨i,j⟩ := v
    rw [Tree.colAt,ker_forestAt_cons] at h
    obtain ⟨F,y,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,g,_⟩ := Option.bind_eq_some_iff.mp y
    obtain ⟨b,t,w⟩ := Option.bind_eq_some_iff.mp g
    cases i with
    | zero =>
      obtain rfl := Option.some.inj (t.symm.trans (first_root u.block))
      have a := List.mem_of_getElem? w
      simp [doubleRoot,lowRoot] at a
      subst e
      rw [g,Option.bind_some] at h
      cases π with
      | nil => contradiction
      | cons v π => obtain ⟨_,_⟩ := v;contradiction
    | succ i =>
      have r := u.outer_col t
      rw [Tree.colAt] at r
      obtain ⟨G,l,b⟩ := Option.bind_eq_some_iff.mp r
      change x.val.val.forestAt z.path = some G at l
      change G.cols[z.col+(i+1)]? = _ at b
      rw [loc,underCol,Tree.forestAt_append,ker_forestAt_cons,g]
      change (x.val.val.forestAt z.path).bind _ = _
      rw [l,Option.bind_some,ker_forestAt_cons,b,Option.bind_some,treeMapCol_eq_map,
        List.getElem?_map,w,Option.map_some,Option.bind_some,Option.bind_some]
      exact ker_forestAt_map _ _ _

theorem at_col (h : d.colAt a = some c) (v : 0 < a.num 0) :
    x.val.val.colAt (loc z a) = some (Tree.mapCol (inc z) c) := by
  by_cases e : a.path = []
  · obtain ⟨π,i⟩ := a;change π = [] at e;subst π
    cases i with
    | zero => exact (lt_irrefl 0 v).elim
    | succ i => exact u.outer_col h
  have eq : (loc z a).col = a.col := by unfold loc underCol;split <;> simp_all
  rw [Tree.colAt,u.deep h e,eq]
  rw [Tree.colAt] at h
  obtain ⟨G,t,m⟩ := Option.bind_eq_some_iff.mp h
  rw [t];simp [ker_map_cols,List.getElem?_map,m]

theorem at_mem (m : a ∈ d.colAddrs) : loc z a ∈ x.val.val.colAddrs := by
  rw [Tree.mem_colAddrs_iff]
  rcases Nat.eq_zero_or_pos (a.num 0) with f|v
  · rw [zero_addr f,root_loc,u.col];rfl
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [u.at_col h v];rfl

theorem at_entry (h : d.entryAt ⟨a,i⟩ = some (q,F)) (v : 0 < a.num 0) :
    x.val.val.entryAt ⟨loc z a,i⟩ = some (inc z q,shift 1 (z.num 0-1) F) := by
  obtain ⟨_,m,t⟩ := Tree.colAt_of_entryAt h
  rw [Tree.entryAt,u.at_col m v,Option.bind_some,treeMapCol_eq_map,List.getElem?_map,t];rfl

theorem raw_at (m : a ∈ d.colAddrs) (v : 0 < a.num 0) :
    R5Z.Phys.raw x.val.val (loc z a) = Tree.mapCol (inc z) (R5Z.Phys.raw d a) := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [R5Z.Phys.raw,R5Z.Phys.raw,h,u.at_col h v];rfl

theorem at_key (h : d.entryAt ⟨a,i⟩ = some (q,F)) (v : 0 < a.num 0) :
    relKey ((loc z a).num 0) ((x.val.val.heightAt ⟨loc z a,i⟩).getD Tree.empty) =
      kappa 1 (z.num 0-1) 1 (relKey (a.num 0+1) F) := by
  rw [Tree.heightAt,u.at_entry h v,u.num_eq,inc,shiftVal,if_pos (by omega)]
  simpa only [one_mul,Option.map_some,Option.getD_some] using relKey_shift 1 (z.num 0-1) 1 (a.num 0+1) (by omega) F
end Site
end R5ZTreeBT
