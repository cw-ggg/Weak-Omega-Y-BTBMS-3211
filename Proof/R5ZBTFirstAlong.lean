import R5ZBTFirstPath
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

variable (s : Slice E T r) (a0 : Ready r T c k)
include s a0

theorem reply (v : 0 < p) (b : c.resolve 0 p = some o) (f : Along E (loc r c) k (p+r)) :
    g (row E (loc r o)) (query E (loc r c) k) =
      (g (row (sub r T) o) (query (sub r T) c k)).map (·+r) := by
  have mo := mem_colAddrs_of_onStack a0.1 ((ColAddr.resolve_spec _ _ _ _).mp b).1
  obtain ⟨l,y⟩ := source s a0 v b f
  rw [read_g,read_g,← idx,← idx,sub_parents,← l,parents,s.col mo (by rw [ColAddr.resolve_num b];exact v),
    ← parents,List.getElem?_map]
  cases m : (parents T o)[idx E (loc r c) (loc r o) k]? with
  | none => rfl
  | some q => exact congrArg some (Nat.sub_add_cancel (y q m)).symm

theorem up_path (path : Along (sub r T) c k q) : Along E (loc r c) k (q+r) := by
  have t := to_along path rfl
  clear path
  induction t with
  | refl => rw [← beginning s a0];exact .refl
  | @tail p q _ e ih =>
    have v : 0 < p := Nat.zero_le q |>.trans_lt (edge_lt s.V e)
    obtain ⟨o,b,m⟩ := (read_edge _ _ _ _ _).mp e
    apply of_along rfl
    exact (to_along ih rfl).tail ((read_edge _ _ _ _ _).mpr ⟨_,lifted_res r b,by rw [reply s a0 v b ih,m];rfl⟩)

theorem down_path (path : Along E (loc r c) k q) : Along (sub r T) c k (q-r) := by
  have t := to_along path rfl
  clear path
  induction t with
  | refl => rw [beginning s a0,Nat.add_sub_cancel];exact .refl
  | @tail p q h e ih =>
    have v := edge_lt s.legal.1 e
    by_cases y : p ≤ r
    · rw [show q-r = p-r by omega];exact ih
    obtain ⟨a,l,m⟩ := (read_edge _ _ _ _ _).mp e
    have lt := ColAddr.resolve_lt l;rw [loc_num] at lt
    obtain ⟨o,b⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 c (p-r)).mpr ⟨by omega,by omega⟩)
    have eq := lifted_res r b
    rw [Nat.sub_add_cancel (by omega : r ≤ p)] at eq
    obtain rfl := Option.some.inj (l.symm.trans eq)
    have f : Along E (loc r c) k (p-r+r) := by rw [Nat.sub_add_cancel (by omega : r ≤ p)];exact of_along rfl h
    rw [reply s a0 (by omega) b f] at m
    obtain ⟨u,g,rfl⟩ := Option.map_eq_some_iff.mp m
    rw [Nat.add_sub_cancel];exact of_along rfl ((to_along ih rfl).tail ((read_edge _ _ _ _ _).mpr ⟨_,b,g⟩))

omit a0 in
theorem Slice.inL : InL (sub r T) := by
  refine ⟨s.V,s.I,s.H,?_,s.S⟩
  intro c m i q t
  have l := parent_lt s.V t
  rw [sub_parents,List.getElem?_map] at t
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp t
  have n := (List.getElem?_eq_some_iff.mp h).1
  have f := ready s.last ((sub_mem _ _ _).mp m) (by omega : 0 < c.num 0) n.le (.inl n)
  apply down_path s f
  apply s.legal.2.2.2.1 _ (position s f).1
  rw [parents,s.col f.1 f.2.1];exact h
end R5ZBTFirst
