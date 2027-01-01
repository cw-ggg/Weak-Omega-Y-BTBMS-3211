import R5ZGraftBTEdit

/-! 底行沿正父回到 2。双裸第二笔对母入口的一裸询问得到 0。 -/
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

theorem new_stripe (b : Stripe F 2) (h : ∀ x ∈ cs, stays 2 x = true) : Stripe (add F cs) 2 := by
  have n : 2 < width F := (List.getElem?_eq_some_iff.mp (show F.cols[2]? = _ from b.2.1)).1
  refine ⟨by decide,by rw [left_col (show Left F (outer 2) from n)];exact b.2.1,?_⟩
  intro i a l m;rw [add,Tree.cols] at m
  rcases lt_or_ge i (width F) with t|t
  · rw [List.getElem?_append_left t] at m;exact b.2.2 i a l m
  rw [List.getElem?_append_right t] at m;exact h _ (List.mem_of_getElem? m)

theorem along_two (h : Stripe E 2) (v : CondV E) (n : 2 < i) (m : outer i ∈ E.colAddrs) :
    Along E (outer i) 0 2 := by
  obtain ⟨b,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  have t : i < width E := (List.getElem?_eq_some_iff.mp (show E.cols[i]? = _ from g)).1
  apply start_path v n;intro j l k
  have y := List.getElem?_eq_getElem (k.trans t)
  have r := h.2.2 _ _ l y
  change E.colAt (outer j) = _ at y
  rw [parents,y,Option.getD_some]
  generalize E.cols[j]'(k.trans t) = c at r ⊢
  cases c with
  | nil => contradiction
  | cons e => exact ⟨e.1,rfl,of_decide_eq_true r⟩

theorem pair_path (h : Stripe E 2) (v : 2 < i) (b : E.colAt (outer i) = some (pair 2)) :
    Along E (outer i) 1 0 := by
  apply of_along rfl;rw [cutStart,if_neg (by decide),parents,b]
  apply Relation.ReflTransGen.single
  apply (read_edge _ _ _ _ _).mpr
  refine ⟨outer 2,outer_path.mpr v,?_⟩
  rw [query,R5Z.Phys.row,R5Z.Phys.raw,h.2.1,R5Z.Phys.row,R5Z.Phys.raw,b]
  change g ([(0,Tree.empty),(0,Tree.empty)] : Row Key) unitQ = some 0
  simp [g,rest,R5Z.BT.pos,keys,unitQ,cursor,cursor_nil_right]

theorem Change.legal (w : Change A (add F cs)) (h : Stripe (add F cs) 2)
    (old : ∀ c, Left F c → (add F cs).colAt c = A.colAt c)
    (hi : ∀ a q, (parents A (spot F a))[0]? = some q →
      (add F cs).colAt (spot F a) = A.colAt (spot F a) → 2 < q) : InL (add F cs) := by
  refine ⟨w.V,w.I,w.H,?_,w.S⟩
  intro c m i q t;change Along _ _ _ _
  rcases w.atCol c with e|⟨u,v,b⟩
  · rw [parents,e,← parents] at t
    have path := w.valid.2.2.2.1 _ (mem_colAddrs_of_parents t) _ _ t
    rcases side F c with l|⟨a,rfl⟩
    · rw [Along,actualKeys,cutStart,parents,e];exact transfer_path (fun o k => (old o (l.stack k)).symm) path
    have g := to_along (show Along A (spot F a) i q from path) rfl
    have k := w.up (by cases i with
      | zero => exact .inr (hi a q t e)
      | succ => exact .inl (query_nonempty (by omega) (List.getElem?_eq_some_iff.mp t).1.le)) g
    exact of_along (E:=add F cs) (c:=spot F a) (k:=i) (by rw [query,R5Z.Phys.row,R5Z.Phys.raw,e]) (by rw [cutStart,parents,e];exact k)
  obtain ⟨π,j⟩ := c
  change π = [] at u;subst π
  change (parents _ (outer j))[i]? = _ at t
  rcases b with ⟨_,b⟩|⟨_,b⟩
  · rw [parents,b] at t
    cases i with
    | zero => obtain rfl := Option.some.inj t;exact along_two h w.V v m
    | succ => simp [bare] at t
  rw [parents,b] at t
  cases i with
  | zero => obtain rfl := Option.some.inj t;exact along_two h w.V v m
  | succ i => cases i with
    | zero => obtain rfl := Option.some.inj t;exact pair_path h v b
    | succ => simp [pair,bare,lowRoot] at t
end R5ZGraftBT
