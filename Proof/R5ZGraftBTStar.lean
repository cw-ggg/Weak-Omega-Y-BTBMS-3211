import R5ZGraftBTValid

/-! 将接在旧表后的双裸孩子改挂为末子树，证明完整合法性。 -/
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
abbrev star (F e : Forest) := add F (chunk (width F) e)

theorem written (F : Forest) (u : DoubleBlock e) :
    adjoin F e = add F (doubleRoot :: (rem (width F) e).cols) := by
  obtain ⟨ds,g⟩ := u.start
  rw [adjoin,← node_cols e,g,ker_shift_node,Tree.cols,List.map_cons,add,rem,Tree.cols,List.tail_cons,ker_shift_node];rfl

theorem spot_end (u : DoubleBlock e) (F : Forest) (a : ColAddr) :
    follow (star F e) (spot F a) = follow (adjoin F e) (spot F a) ∧
    (a.num 0 ≠ 0 → (star F e).colAt (spot F a) = (adjoin F e).colAt (spot F a)) := by
  rw [written F u,star,chunk,right_col,right_col]
  obtain ⟨π,j⟩ := a
  cases π with
  | nil =>
    constructor
    · change List.drop (F.cols.length+j+1) (F.cols ++ _) = List.drop (F.cols.length+j+1) (F.cols ++ _)
      rw [Nat.add_assoc,← List.drop_drop,List.drop_left,List.drop_succ_cons,← List.drop_drop,List.drop_left,List.drop_succ_cons]
    cases j with
    | zero => exact fun h => (h (outer_num 0)).elim
    | succ => exact fun _ => rfl
  | cons x π =>
    obtain ⟨i,k⟩ := x
    simp only [follow,spot,underCol,List.nil_append,ker_forestAt_cons,add,Tree.cols,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Tree.colAt]
    cases i with
    | zero => cases k with
      | zero => exact ⟨rfl,fun _ => rfl⟩
      | succ => exact ⟨rfl,fun _ => rfl⟩
    | succ => exact ⟨rfl,fun _ => rfl⟩

theorem enter (F e : Forest) : (star F e).colAt (outer (width F)) = some (pair 2) := by
  rw [← first_spot,star,right_col];rfl

theorem edited (s : Strong x.val.val) (t : 2 < width x.val.val) (u : Supplied e) :
    Change (adjoin x.val.val e) (star x.val.val e) := by
  refine ⟨R5ZBTAdmit.valid s u,?_⟩
  intro c
  rcases side x.val.val c with l|⟨a,rfl⟩
  · left;rw [star,left_col l,l.col]
  rcases Nat.eq_zero_or_pos (a.num 0) with g|g
  · rw [zero_addr g,first_spot];exact .inr ⟨rfl,t,.inr ⟨first_col u.1 _,enter _ _⟩⟩
  exact .inl ((spot_end u.1 _ a).2 g.ne')

theorem spot_high (s : Strong x.val.val) (u : Supplied e) (n : a.num 0 ≠ 0)
    (m : a ∈ e.colAddrs) : ∃ q, (parents (adjoin x.val.val e) (spot x.val.val a))[0]? = some q ∧ width x.val.val ≤ q := by
  have h := R5ZBTAdmit.positive s
  have st : Stripe (adjoin x.val.val e) (width x.val.val) := by
    refine ⟨h,first_col u.1 _,?_⟩
    intro i b l t
    rw [written _ u.1,add,Tree.cols,List.getElem?_append_right l.le] at t
    obtain ⟨j,g⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt l).ne'
    rw [g,List.getElem?_cons_succ] at t
    have z := high_shift (p:=width x.val.val-1) (r:=width x.val.val) (Nat.sub_lt h (by decide)) u.1
    rw [Nat.sub_add_cancel h] at z;exact z _ (List.mem_of_getElem? t)
  apply st.high (R5ZBTAdmit.valid s u) ((spot_mem _ _ _).mpr m)
  have g := spot_resolve x.val.val (root_resolve (c:=a) (Nat.pos_of_ne_zero n))
  rwa [first_spot,Nat.add_zero] at g

theorem star_legal (st : Stripe x.val.val 2) (s : Strong x.val.val) (t : 2 < width x.val.val) (u : Supplied e) :
    InL (star x.val.val e) := by
  have y := edited s t u
  apply y.legal (new_stripe st ?_) (fun _ l => by rw [left_col l,l.col])
  · intro a q k g
    by_cases b : a.num 0 = 0
    · rw [zero_addr b,first_spot,show x.val.val.cols.length = width x.val.val from rfl,enter,first_col u.1] at g
      contradiction
    obtain ⟨r,f,w⟩ := spot_high s u b ((spot_mem _ _ _).mp (mem_colAddrs_of_parents k))
    obtain rfl := Option.some.inj (f.symm.trans k);exact t.trans_le w
  intro b m;rcases List.mem_cons.mp m with rfl|m
  · exact by decide
  have l := high_shift t u.1 _ m
  cases b with
  | nil => contradiction
  | cons x xs => exact decide_eq_true ((show 2 ≤ 3 by decide).trans (of_decide_eq_true l))
end R5ZGraftBT
