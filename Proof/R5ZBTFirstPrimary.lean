import R5ZBTFirstClip
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

open R5ZBTAdmit (spot positive paid)

abbrev frame (A d : Forest) := rooted (shift 1 (A.cols.length-1) (kept d))

theorem rooted_last (h : Last r F) : Last r (rooted F) := by
  rw [Last,rooted,labels_cons,node_cols];exact h.root

theorem reset (v : 0 < F.cols.length) (d : Forest) : sub F.cols.length (frame F d) = primary d := by
  rw [frame,sub_root,primary,material,removeBase,sub,shift,treeMap_map]
  have e : (fun x => x - F.cols.length) ∘ shiftVal 1 (F.cols.length-1) = (·-1) := by
    funext i;rw [Function.comp_apply,shiftVal];split <;> omega
  rw [e]

theorem extract (s : Strong x.val.val) (u : Supplied (clip d (endAt d)))
    (st : IsStd (adjoin x.val.val (clip d (endAt d)))) :
    Slice (adjoin x.val.val (clip d (endAt d))) (frame x.val.val d) x.val.val.cols.length := by
  refine ⟨rfl,R5ZBTAdmit.first_col u.1 _,?_,rooted_last ((kept_last _).shifted (positive s)),std_inL st⟩
  change Tree.node ((x.val.val.cols ++ (shift 1 (x.val.val.cols.length-1) (clip d (endAt d))).cols).drop (x.val.val.cols.length+1)) = _
  rw [← List.drop_drop,List.drop_left,clip,ker_shift_node,Tree.cols,List.map_cons,List.drop_succ_cons,List.drop_zero,
    frame,rooted,Tree.cols,List.tail_cons,shift,ker_map_cols]

theorem paid_kept (s : Strong x.val.val) (u : Supplied (clip d (endAt d)))
    (b : best (clip d (endAt d)) ≤ best d) (e : best d = primary d) :
    Paid (adjoin x.val.val (clip d (endAt d))) (frame x.val.val d) x.val.val.cols.length := by
  intro c k up path
  rw [reset (positive s),← e]
  have m := (isUpward_iff_parents_D7.mp up).1
  have z : loc x.val.val.cols.length c = spot x.val.val c := rfl
  rw [z] at m up path ⊢
  rw [mat_spot s ((R5ZBTAdmit.spot_mem _ _ _).mp m)]
  exact (paid s u up path).trans b

theorem primary_native (u : Supplied d) (e : best d = primary d) : Native (primary d) := by
  obtain ⟨p,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨a,t,b⟩ := clipped p h (endAt d)
  have v := positive h.1
  rw [← reset v]
  apply (extract h.1 a t).native t (paid_kept h.1 a b e) (y:=y)
  rw [reset v,← e];exact (best_strict p h).le
end R5ZBTFirst
