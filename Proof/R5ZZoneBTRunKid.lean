import R5ZZoneBTRunSibling

/-! 一个被剥出的低孩子内部只能保留 0 或使用本孩子起点以后的号。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
variable {r i j k p q b : ℕ} {E F d : Forest} {c o : ColAddr} {a : Column} {f : ℕ → ℕ}
    {π : List (ℕ × ℕ)} {cs ds bs ts : List Column} {s : Stack} {x y : Cut}

theorem at_pair (std : IsStd E) (t : E.colAt o = some (pair p))
    (e : (after E o).cols = bs ++ ts) (hi : ∀ a ∈ bs, stays (p+1) a = true)
    (fix : ∀ i, Above (o.num 0) i → f i = i) : Tree.map f (.node bs) = .node bs := by
  obtain ⟨π,i⟩ := o
  have l := t
  rw [Tree.colAt] at l
  obtain ⟨F,z,u⟩ := Option.bind_eq_some_iff.mp l
  rw [after,follow,z,Option.getD_some,Tree.cols] at e
  let ds := F.cols.take (i+1)
  let r := (atCol π i).num 0
  have y : ds.length = i+1 := by
    rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp u).1]
  have k : F.cols = ds ++ (bs ++ ts) := by rw [← e,List.take_append_drop]
  have w : Fence E r (atCol π i) := fun _ _ g h => (g.not_gt (ColAddr.resolve_lt h)).elim
  have v : Fence E r (atCol π ds.length) := by
    rw [y];exact w.next (.inl ⟨_,t⟩) (by simp [ColAddr.num,Nat.add_assoc]) (same_resolve _ (Nat.lt_succ_self _))
  apply Fence.fix std fix v (by simp [ColAddr.num,y]) z k
  intro a m
  obtain ⟨ls,rs,g⟩ := List.append_of_mem m
  have eq : F.cols = (ds ++ ls) ++ a::(rs ++ ts) := by simp [k,g]
  have st := hi _ m
  cases a with
  | nil => contradiction
  | cons h es =>
    have l : p+1 ≤ h.1 := of_decide_eq_true st
    have first : (parents E (atCol π (ds ++ ls).length))[0]? = some h.1 := by
      rw [parents,address z eq];rfl
    apply decide_eq_true
    by_contra! less
    have rr := same_resolve (i:=i) (j:=(ds ++ ls).length) π (by simp [y];omega)
    exact (Nat.ne_of_gt l (same_parent std t rr first (by omega) less))

theorem next_pair (std : IsStd E) (t : E.colAt o = some (pair p))
    (e : (after E o).cols = bs ++ a::ts) (hi : first a = some p) : a = bare p ∨ a = pair p := by
  obtain ⟨π,i⟩ := o
  have l := t
  rw [Tree.colAt] at l
  obtain ⟨F,z,u⟩ := Option.bind_eq_some_iff.mp l
  rw [after,follow,z,Option.getD_some,Tree.cols] at e
  let ds := F.cols.take (i+1)
  have y : ds.length = i+1 := by
    rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp u).1]
  have k : F.cols = (ds ++ bs) ++ a::ts := by rw [List.append_assoc,← e,List.take_append_drop]
  have rr := same_resolve (i:=i) (j:=(ds ++ bs).length) π (by simp [y];omega)
  have first : (parents E (atCol π (ds ++ bs).length))[0]? = some p := by
    rw [parents,address z k];cases a <;> exact hi
  have g := pair_sibling std t rr first
  rwa [address z k,Option.some.injEq,Option.some.injEq] at g

theorem pair_site (h : Admission x y d) (z : Context d s (pair p::cs)) (ne : cs ≠ []) :
    ∃ b o, y.val.val.colAt o = some (pair (raised b p)) ∧ o.num 0 = s.length+1+b ∧
      (after y.val.val o).cols = moved b cs := by
  have a := z 1 _ (visit_iff.mpr ⟨[],pair p,cs,rfl,.inr ⟨ne,rfl⟩⟩)
  simp only [Mark.extend,List.map_nil,List.append_nil] at a
  let b := x.val.val.cols.length-1
  have w : x.val.val.cols.length = 1+b := by
    have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
    unfold b;omega
  have v := move_visit (raised b) a
  have e : y.val.val.cols = x.val.val.cols ++ (d.map (raised b)).cols := by rw [h.2.2];rfl
  obtain ⟨c,_,n,_,t,u⟩ := locate (π:=[]) (E:=y.val.val) rfl (visit_prepend e v)
  simp only [Mark.extend,Mark.map,List.length_append,List.length_map,level,List.map_nil,List.sum_nil,
    Nat.zero_add,w] at n t u
  refine ⟨b,c,t,by omega,?_⟩
  rw [u,ker_map_cols];rfl
end R5ZZoneBTRun
