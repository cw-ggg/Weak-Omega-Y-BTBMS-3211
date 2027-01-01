import R5ZFrontBTReturnOne
import R5ZHistRunQuiet

/-! 两裸只能发生在实双裸列。正位一裸返回把重复保留列归到首个入口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZSupportBT R5ZFrontBTGate
open R5ZBTMaterial (mat unitQ)
open R5ZStableBT (decodeHead)
open R5ZFan (outer)
variable {F H : Forest} {c z o : ColAddr} {k i p u v : ℕ}

def duo (u p : ℕ) : Column := [(u,.empty),(p,.empty)]

theorem two_query (up : IsUpward F c k 0) (q : query F c k = two) :
    k = 2 ∧ ∃ u p, F.colAt c = some (duo u p) := by
  obtain ⟨b,get⟩ := Option.isSome_iff_exists.mp
    ((Tree.mem_colAddrs_iff _ _).mp (isUpward_iff_parents_D7.mp up).1)
  have h := R5ZRaiseNativeBT.up_end up
  rw [parents,get,Option.getD_some,List.length_map] at h
  have all : ∀ e ∈ b, e.2 = Tree.empty := by
    rintro ⟨p,X⟩ m
    obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp m
    apply R5Z.HistRun.due_empty (z:=c.num 0) (r:=row F c) (p:=p) (i:=i)
    · rw [row,raw,get,Option.getD_some,priceRow,List.getElem?_map,a];rfl
    exact (cutQuery_mono _ ((List.getElem?_eq_some_iff.mp a).1.trans_eq h.symm)).trans_eq q
  have keysEq : keys (row F c) = List.replicate k Tree.empty := by
    rw [row,raw,get,Option.getD_some,priceRow,keys,List.map_map]
    refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map,h],?_⟩
    intro a m;obtain ⟨e,j,rfl⟩ := List.mem_map.mp m
    simp only [Function.comp_apply,all e j];rfl
  rw [query,keysEq,cutQuery,List.take_of_length_le (by simp),
    nu_of_noninc (List.pairwise_replicate.mpr (.inr le_rfl))] at q
  have eq := congrArg List.length q
  rw [List.length_replicate] at eq
  change k = 2 at eq
  have len := h.symm.trans eq
  refine ⟨eq,?_⟩
  match b with
  | [] => contradiction
  | [_] => simp at len
  | (u,X)::(p,Y)::T =>
    have e : X = Tree.empty := all _ (.head _)
    have g : Y = Tree.empty := all _ (.tail _ (.head _))
    have t : T = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
    subst X Y T;exact ⟨u,p,get⟩

structure Paid (F : Forest) (c : ColAddr) (u p : ℕ) : Prop where
  get : F.colAt c = some (duo u p)
  path : GPath F c two p 0

/-- 走到该列后，它以所余的第二裸发向 p。 -/
structure Sender (F : Forest) (c z : ColAddr) (p : ℕ) : Prop where
  seen : c.resolve 0 (z.num 0) = some z
  path : Along F c 1 (z.num 0)
  col : ∃ v, F.colAt z = some (duo v p)

def Entrance (F : Forest) (c : ColAddr) :=
  ∃ u p, Paid F c u p ∧ ¬ ∃ z, Sender F c z p

theorem paid_of_two (up : IsUpward F c k 0) (q : query F c k = two) (a : Along F c k 0) :
    ∃ u p, Paid F c u p := by
  obtain ⟨rfl,u,p,h⟩ := two_query up q
  have b := to_along a q
  rw [show cutStart F c 2 = p by rw [cutStart,parents,h];rfl] at b
  exact ⟨u,p,h,b⟩

theorem Sender.retain (a : Paid F c u p) (h : Sender F c z p) (l : CondV F) :
    ∃ v, Paid F z v p := by
  obtain ⟨v,e⟩ := h.col
  have lt : p < z.num 0 := parent_lt (k:=1) l (by rw [parents,e];rfl)
  exact ⟨v,e,(path_congr_stack l (fun _ i => (ColAddr.resolve_of_resolve_lt h.seen i).symm) lt).mp a.path⟩

theorem Sender.le (s : Provisional H) (a : Paid (decodeHead H) c u p)
    (h : Sender (decodeHead H) c z p) : mat (decodeHead H) c ≤ mat (decodeHead H) z := by
  let E := decodeHead H
  obtain ⟨v,e⟩ := h.col
  have lt : p < z.num 0 := parent_lt (k:=1) s.legal.1 (by rw [parents,e];rfl)
  have up : IsUpward E c 1 (z.num 0) := by
    apply isUpward_iff_parents_D7.mpr
    refine ⟨(Tree.mem_colAddrs_iff _ _).mpr (by rw [a.get];rfl),?_,?_⟩
    · rw [parents,a.get];exact Nat.le_succ _
    intro q g;rw [parents,a.get] at g;exact (Option.some.inj (show some p = some q from g)).symm.trans_lt lt
  have b := s.checked up (by simp [InLevel]) h.path h.seen (fun b => (Nat.ne_of_gt ((Nat.zero_le _).trans_lt lt)) b.1)
  have posEq : pos (row E z) (query E c 1) = 1 := by
    rw [query,row,raw,e,row,raw,a.get]
    change cursor [Tree.empty,Tree.empty] unitQ = 1
    simp [cursor,unitQ,cursor_nil_right]
  have fix : Tree.mapCol (shiftVal (z.num 0) (c.num 0-z.num 0)) [(p,Tree.empty)] = [(p,Tree.empty)] := by
    simp [treeMapCol_eq_map,shiftVal,lt.not_ge,Tree.empty,Tree.map,Tree.mapCols]
  rw [suffix,suffix,posEq,raw,raw,a.get,e,Option.getD_some,Option.getD_some,duo,duo,
    List.drop_succ_cons,List.drop_zero,List.drop_succ_cons,List.drop_zero,ker_shift_node,List.map_cons,fix,board_le] at b
  have l : after E c ≤ shift (z.num 0) (c.num 0-z.num 0) (after E z) := by
    rw [after,after,ker_shift_node,board_le]
    exact ((cons_cases b).resolve_left (lt_irrefl _)).2
  rw [mat,mat,material,material,rooted_le,remove_le]
  have g := gap_comp (x:=0) (u:=z.num 0) (z:=z.num 0) (c.num 0-z.num 0) (Nat.zero_le _) le_rfl
    (removeBase (z.num 0) (after E z))
  rw [Nat.sub_zero,Nat.add_sub_of_le (ColAddr.resolve_lt h.seen).le,Nat.sub_zero] at g
  rw [←g];exact l.trans (shift_le_shift_D3 _ _ (remove_le.mp le_rfl))

theorem first_entry (s : Provisional H) (a : Paid (decodeHead H) c u p) :
    ∃ z, Entrance (decodeHead H) z ∧ mat (decodeHead H) c ≤ mat (decodeHead H) z := by
  induction N : c.num 0 using Nat.strongRecOn generalizing c u with
  | ind n ih =>
    by_cases j : ∃ z, Sender (decodeHead H) c z p
    · obtain ⟨z,h⟩ := j
      obtain ⟨v,g⟩ := h.retain a s.legal.1
      obtain ⟨o,b,l⟩ := ih _ ((ColAddr.resolve_lt h.seen).trans_eq N) g rfl
      exact ⟨o,b,(h.le s a).trans l⟩
    exact ⟨c,⟨u,p,a,j⟩,le_rfl⟩
end R5ZFrontBTReturn
