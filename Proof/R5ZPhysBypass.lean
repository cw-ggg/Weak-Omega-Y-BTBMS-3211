import R5ZPhysRows

/-! 从原生 A 及标准切口导出实付 B 的相邻换父判据，接入 Y 的真行路径。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {A S : Stack} {c o : ColAddr} {k m i p : ℕ} {W : List Key}

theorem native_bound (std : IsStd E) (s : StackAt E c A) (pre : A <+: S)
    (left : (parents E c)[k]? = some m) (right : (parents E c)[k+1]? = some i)
    (lt : i < m) : (answers S (query E c (k+1))).bound m i (tokens ((row E c).drop (k+1))) := by
  have h := std_inL std
  have a := h.2.2.2.1 c (mem_colAddrs_of_parents left) _ _ right
  rw [query_eq] at a
  have start : cutStart E c (k+1) = m := by simp [cutStart,left]
  change GPath E c (query E c (k+1)) (cutStart E c (k+1)) i at a
  rw [start] at a
  obtain ⟨p,path,edge⟩ := a.cases_tail.resolve_left lt.ne
  have high := edge_lt h.1 edge
  have n : Noninc (query E c (k+1)) := cutQuery_noninc _ _
  refine ⟨p,real_reach s pre n path,real_step s pre n edge,?_⟩
  obtain ⟨o,r,_⟩ := (read_edge _ _ _ _ _).mp edge
  rw [real_rest s pre r n]
  have up : IsUpward E c (k+1) p := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents right,(List.getElem?_eq_some_iff.mp right).1.le,
     fun q z => (Option.some.inj (z.symm.trans right)).trans_lt high⟩
  have past : Along E c (k+1) p := of_along rfl (by rw [start];exact path)
  exact (strict_exit std up (fun e => (Nat.succ_ne_zero _ e).elim) past r).weak

variable {Z T : List (Token Key)} {a b : Key}

theorem native_adjacent (std : IsStd E) (s : StackAt E c A) (pre : A <+: S)
    (e : tokens (row E c) = Z ++ toLex (m,a) :: toLex (i,b) :: T) (lt : i < m)
    (w : OY.Physical.amount (Z ++ [toLex (m,a)]) = W) :
    (answers S W).bound m i (toLex (i,b) :: T) := by
  let P := Z.map ofLex
  have z : tokens P = Z := by simp [P,tokens,Function.comp_def]
  have y : tokens (T.map ofLex) = T := by simp [tokens,Function.comp_def]
  have data : row E c = P ++ (m,a) :: (i,b) :: T.map ofLex := by
    apply tokens_inj
    rw [tokens_append,z,tokens_cons,tokens_cons,y,e]
  have left : (parents E c)[P.length]? = some m := by
    rw [← parent_row,data,PhysBT.parent,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have right : (parents E c)[P.length+1]? = some i := by
    rw [← parent_row,data,PhysBT.parent,List.getElem?_append_right (Nat.le_succ _),show P.length.succ-P.length = 1 by omega];rfl
  have q : query E c (P.length+1) = W := by
    rw [query,data,cutQuery,keys,← List.map_take,List.take_append,List.take_of_length_le (Nat.le_succ _),
      Nat.add_sub_cancel_left]
    change amount (P ++ [(m,a)]) = _
    rw [← same_amount,tokens_append,z]
    exact w
  have d := native_bound std s pre left right lt
  rw [q,data,List.drop_length_add_append] at d
  rw [show List.drop 1 ((m,a) :: (i,b) :: T.map ofLex) = (i,b) :: T.map ofLex from rfl,
    tokens_cons,y] at d
  exact d

/-- 原生准入表每次实付重查所需的全部旧列 B。 -/
theorem native_bypass (std : IsStd E) (s : StackAt E c S) (W : List Key) :
    OY.Physical.Bypass (prices S) (whereLive S) W := by
  intro q m i Z a b T live e lt w
  obtain ⟨o,r,_⟩ := s.slot q live
  apply native_adjacent std (s.prefix r) (List.take_prefix _ _) _ lt w
  rw [← s.earlier r]
  exact e

end R5Z.Phys
