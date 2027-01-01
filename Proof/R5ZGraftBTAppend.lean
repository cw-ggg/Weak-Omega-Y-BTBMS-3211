import R5ZGraftBTOrder

/-! 旧切口在附高内的后体不变。在外层，只有旧预测完全覆盖到块尾时才要比较一段额外的复制。 -/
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
abbrev add (F : Forest) (cs : List Column) : Forest := .node (F.cols ++ cs)
abbrev test (E : Forest) (c o : ColAddr) (k q : ℕ) :=
  suffix E c k ≤ shift q (c.num 0-q) (suffix E o (R5Z.BT.pos (R5Z.Phys.row E o) (query E c k)))

theorem left_col (l : Left F c) : (add F cs).colAt c = F.colAt c := by
  obtain ⟨π,j⟩ := c
  cases π with
  | nil => exact List.getElem?_append_left (show j < F.cols.length from l)
  | cons u π =>
    obtain ⟨i,k⟩ := u
    change i < F.cols.length at l
    conv_rhs => rw [← node_cols F]
    simp [add,colAt_node_cons,List.getElem?_append_left l]

theorem left_follow (l : Left F c) :
    follow (add F cs) c = follow F c ++ (if c.path = [] then cs else []) := by
  obtain ⟨π,j⟩ := c
  cases π with
  | nil => exact List.drop_append_of_le_length (show j+1 ≤ F.cols.length from l)
  | cons u π =>
    obtain ⟨i,k⟩ := u
    change i < F.cols.length at l
    cases F; simp [follow,add,ker_forestAt_cons,Tree.cols] at l ⊢;rw [List.getElem?_append_left l]

theorem left_path (l : Left F c) (u : Along (add F cs) c k q) : Along F c k q := by
  rw [Along,actualKeys,cutStart,parents,left_col l] at u
  exact transfer_path (fun _ t => left_col (l.stack t)) u

theorem left_test (std : IsStd F) (l : Left F c) (up : IsUpward (add F cs) c k q)
    (lev : InLevel c k q) (path : Along (add F cs) c k q) (res : c.resolve 0 q = some o)
    (edge : ∀ t, c = outer t → board cs ≤ board ((F.cols.drop (width F-(t-q))).map
       (Tree.mapCol (shiftVal q (t-q))))) : test (add F cs) c o k q := by
  have lo := l.stack ((ColAddr.resolve_spec _ _ _ _).mp res).1
  rw [IsUpward,left_col l,← IsUpward] at up
  have b := native_cut std up lev (left_path l path) res
  rw [test,suffix,suffix,query,R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,left_col l,
    left_col lo,left_follow l,left_follow lo,ker_shift_node,List.map_cons,List.map_append,← List.cons_append,
    ← List.cons_append,board_le]
  rw [suffix,suffix,query,R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,ker_shift_node,List.map_cons,board_lt] at b
  apply le_trans _ (show board _ ≤ board (_ ++ _) from le_of_not_gt ((List.prefix_append _ _).map tokens).le)
  split
  · next eq =>
    obtain ⟨π,t⟩ := c
    change π = [] at eq;subst π
    have rt : (outer t).resolve 0 q = some (outer q) := outer_path.mpr ((ColAddr.resolve_lt res).trans_eq (outer_num t))
    obtain rfl := Option.some.inj (res.symm.trans rt)
    have y : q < t := (ColAddr.resolve_lt res).trans_eq (outer_num t)
    change t < F.cols.length at l
    have m := edge t rfl
    by_contra! f
    obtain ⟨zs,g,w⟩ := board_interval b.le f
    obtain h := (List.cons.inj (show _ :: _ = _ :: _ from g)).2
    have e := congrArg (List.drop (F.cols.drop (t+1)).length) h
    rw [show ColAddr.num 0 ⟨[],t⟩ = t from outer_num t] at e
    change List.drop _ ((F.cols.drop (q+1)).map (Tree.mapCol (shiftVal q (t-q)))) =
      List.drop (F.cols.drop (t+1)).length (F.cols.drop (t+1) ++ zs) at e
    rw [List.drop_left,← List.map_drop,List.drop_drop,List.length_drop,
      show q+1+(F.cols.length-(t+1)) = width F-(t-q) by unfold R5ZTreeBT.width;omega] at e
    exact m.not_gt (by rw [e];exact w)
  rw [List.append_nil];exact b.le

theorem start_path (ok : CondV E) (p : 2 < n)
    (high : ∀ i, 2 < i → i < n → ∃ q, (parents E (outer i))[0]? = some q ∧ 2 ≤ q) :
    Along E (outer n) 0 2 := by
  have aux (i : ℕ) (l : 2 ≤ i) (h : i < n) : R5Z.Phys.Base E (outer n) i 2 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rcases l.eq_or_lt with rfl|l
      · exact .refl
      obtain ⟨q,t,g⟩ := high _ l h
      have a : q < i := (parent_lt ok t).trans_eq (outer_num i)
      apply Relation.ReflTransGen.head _ (ih q a g (by omega))
      refine ⟨outer i,outer_path.mpr h,?_⟩
      rw [Scan.resp_eq_parents,cursor_nil_right];exact t
  simpa only [Along,cutStart,if_true,cutQuery_zero,outer_num] using aux (n-1) (by omega) (by omega)

theorem right_col (F : Forest) (cs : List Column) (a : ColAddr) :
    (add F cs).colAt (spot F a) = (Tree.node cs).colAt a := by
  obtain ⟨π,j⟩ := a
  cases π with
  | nil => simp [add,spot,underCol,Tree.colAt,Tree.forestAt,Tree.cols,List.getElem?_append_right (Nat.le_add_right _ _)]
  | cons r π =>
    obtain ⟨i,k⟩ := r
    simp [add,spot,underCol,colAt_node_cons,List.getElem?_append_right (Nat.le_add_right _ _)]
end R5ZGraftBT
