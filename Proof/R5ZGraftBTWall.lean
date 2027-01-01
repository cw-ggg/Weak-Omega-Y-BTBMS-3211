import R5ZGraftBTInside

/-! 普通尾的非空查询不能越过单裸。早于尾入口的付款必停在被填空根处。 -/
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
theorem guard (t : 2 < width F) (ok : InL (appendV F v)) (m : a ∈ v.colAddrs) :
    Wall (appendV F v) (width F) (spot F a) := by
  intro i o l r
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have k := ColAddr.resolve_lt r
  rw [spot,num_underCol,outer_num] at k;unfold R5ZTreeBT.width at k
  obtain ⟨o',u⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a j).mpr ⟨by omega,by omega⟩)
  obtain rfl := Option.some.inj (r.symm.trans (spot_resolve F u))
  have g := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp u).1
  have h := weak_raw t ok g
  cases e : R5Z.Phys.raw v o' with
  | nil =>
    rw [e,paint_nil] at h
    obtain ⟨b,f⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp ((weak_mem _ _ _).mpr g))
    rw [R5Z.Phys.raw,f,Option.getD_some] at h;exact .inl ⟨2,by rw [f,h]⟩
  | cons d ds =>
    right;rw [parents,← R5Z.Phys.raw,h,e,paint_ne (List.cons_ne_nil _ _)]
    intro q y;obtain ⟨e,b,rfl⟩ := List.mem_map.mp y;exact raised_high _ _ _ b

theorem empty_low (t : 2 < width F) (ok : InL (appendV F v)) (low : q < width F)
    (up : IsUpward (appendV F v) (spot F a) k q) (path : Along (appendV F v) (spot F a) k q) :
    R5Z.Phys.raw v a = [] := by
  obtain ⟨m,n,y⟩ := isUpward_iff_parents_D7.mp up
  rw [weak_mem] at m
  by_contra g
  have h : ∀ p ∈ parents (appendV F v) (spot F a), width F ≤ p := by
    rw [parents,← R5Z.Phys.raw,weak_raw t ok m,paint_ne g]
    intro p y;obtain ⟨e,b,rfl⟩ := List.mem_map.mp y;exact raised_high _ _ _ b
  have eq : k = (parents (appendV F v) (spot F a)).length := by
    apply n.eq_or_lt.resolve_right;intro r
    exact low.not_ge ((h _ (List.getElem_mem r)).trans (y _ (List.getElem?_eq_getElem r)).le)
  have z : 0 < k := by
    rw [eq,parents,List.length_map,← R5Z.Phys.raw,weak_raw t ok m,paint_ne g,raiseCol,treeMapCol_eq_map,List.length_map]
    exact List.length_pos_of_ne_nil g
  apply low.not_ge
  apply (guard t ok m).path _ (cutQuery_noninc _ _) _ path
  · cases k with
    | zero => contradiction
    | succ k => apply boundary_ne_nil;simpa [parents,actualKeys] using (show k < (parents (appendV F v) (spot F a)).length from n)
  rw [cutStart,if_neg z.ne',List.getElem?_eq_getElem (show k-1 < (parents (appendV F v) (spot F a)).length by omega),Option.getD_some]
  exact h _ (List.getElem_mem _)

theorem single_query (b : E.colAt (outer i) = some (bare 2)) (st : Stripe E 2) :
    R5Z.BT.pos (R5Z.Phys.row E (outer 2)) (query E (outer i) 1) = 1 := by
  rw [query,R5Z.Phys.row,R5Z.Phys.raw,st.2.1,R5Z.Phys.row,R5Z.Phys.raw,b]
  change cursor [Tree.empty,Tree.empty] unitQ = 1;simp [unitQ,cursor,cursor_nil_right]

theorem extra_bound (a : R5Global.Ordinary.Clean y) (s : Strong F) (t : y.val.val < F) : extra y.val.val ≤ F := by
  by_contra! b
  have p := R5ZBTZone.prefix_sandwich a t.le b.le (List.prefix_refl _) s
  exact t.not_ge (R5ZPaste.prefix_le p)
end R5ZGraftBT
