import R5WHistoryAudit

/-! Actual entries, condition A, ancestry and one-empty-query support. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank
noncomputable section
variable {E : Forest} {x p k : Nat} {a : ColAddr} {c : Col}

theorem parent_std (hc : E.colAt a = some c) :
    Parent StdM (encode (col c)) k p ↔ (parents E a)[k]? = some p := by
  simp only [Parent,len_col,parents,hc,Option.getD_some,entries,List.length_map,List.getElem?_map]
  by_cases l : k < c.length
  · rw [and_iff_right l,get_std,cells_col,entries,List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem l]
    change StdM.left (StdM.pair (c[k].1+1) (encode (enc c[k].2))) = p+1 ↔ _
    rw [StdM.left_pair];simp
  simp [l]

theorem ancestor_std (v : Visible E x a) (src : InL E) (hc : E.colAt a = some c) (l : p < a.num 0) :
    Ancestor StdM x (a.num 0) (encode (col c)) p ↔ ∃ o, a.resolve 0 p = some o ∧ Under E o a := by
  rw [← v.upper src l]
  simp only [Ancestor,parent_std hc]
  rfl

theorem condition_std (v : Visible E x a) (src : InL E) (hc : E.colAt a = some c)
    (hp : (parents E a)[k]? = some p) : ConditionA StdM x (a.num 0) (encode (col c)) k p := by
  have path := src.2.2.2.1 a (mem_colAddrs_of_parents hp) k p hp
  refine ⟨correct_std _ _,?_⟩
  rw [← asks_cut hc] at path
  cases k with
  | zero =>
    have u := parent_lt_num src.1 hp
    have l : a.num 0 - 1 < a.num 0 := by omega
    exact ⟨_,l,(v.path src c 0 l p).mpr (by simpa using path),.inl ⟨rfl,show a.num 0 = a.num 0 - 1 + 1 by omega⟩⟩
  | succ k =>
    have l : k < (parents E a).length := (Nat.lt_succ_self _).trans (List.getElem?_eq_some_iff.mp hp).1
    have prev := List.getElem?_eq_getElem l
    have b := parent_lt_num src.1 prev
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,prev,Option.getD_some] at path
    exact ⟨_,b,(v.path src c (k+1) b p).mpr path,.inr ⟨k,Nat.lt_succ_self _,rfl,(parent_std hc).mpr prev⟩⟩

theorem prior_std (v : Visible E x a) (src : InL E) {o : ColAddr}
    (le : o.num 0 ≤ a.num 0) (row : (cells x).getD (o.num 0) 0 = encode (col ((E.colAt o).getD [])))
    (same : ∀ j, j < o.num 0 → a.resolve 0 j = o.resolve 0 j) (old : Old E o p) :
    Prior StdM x (a.num 0) (o.num 0) p := by
  obtain ⟨y,e,r⟩ := old
  have l := parent_lt_num src.1 (show (parents E o)[cursor (actualKeys E o) one]? = some y by
    rw [← Scan.resp_eq_parents];exact e)
  have eq : once StdM x (a.num 0) = encode (request x (a.num 0) single 1) := by
    simp only [request,single,col,List.map_cons,List.map_nil,cell,enc_empty];rfl
  rw [Prior,eq]
  refine ⟨y,l,?_,(v.path src single 1 (l.trans_le le) p).mpr ?_⟩
  · rw [reply_eq,reply_std rfl le row,asks_one,e];rfl
  rw [asks_one]; exact (path_congr_stack src.1 same l).mpr r

theorem kept_std (hc : E.colAt a = some c) (hp : (parents E a)[k]? = some p)
    (keep : StdM.zero < k ∨ StdM.right (get StdM (encode (col c)) StdM.zero) ≠ StdM.zero) :
    cursor (actualKeys E a) one ≤ k := by
  cases c with
  | nil => simp [parents,hc] at hp
  | cons e es =>
    have g := get_col (col (e::es)) 0 (by simp [entries])
    rw [actualKeys,hc,Option.getD_some,List.map_cons,one,cursor]
    have low : ¬(relKey (a.num 0) e.2 : WithTop Key) < ↑(Tree.empty : Key) := by
      rw [WithTop.coe_lt_coe]
      by_cases h : e.2 = Tree.empty
      · rw [h];exact lt_irrefl _
      exact (relKey_empty_lt (a := 0) (b := a.num 0) (Forest.empty_lt h)).not_gt
    rw [if_neg low]
    split
    · next eq =>
      rw [cursor_nil_right]
      rcases keep with l|n
      · exact l
      have empty : e.2 = Tree.empty := by
        by_contra h
        exact (relKey_empty_lt (a := 0) (b := a.num 0) (Forest.empty_lt h)).ne (WithTop.coe_inj.mp eq.symm)
      change StdM.right (get StdM (encode (col (e::es))) 0) ≠ _ at n
      simp only [g,entries,List.map_cons,List.getElem_cons_zero,cell,empty,enc_empty] at n
      change StdM.right (StdM.pair (e.1+1) StdM.zero) ≠ _ at n
      rw [StdM.right_pair] at n
      exact (n rfl).elim
    rw [cursor_nil_right];exact Nat.zero_le _

theorem checkRow_std (v : Visible E x a) (src : InL E) (hc : E.colAt a = some c)
    (here : (cells x).getD (a.num 0) 0 = encode (col c)) :
    CheckRow StdM x (a.num 0) (encode (col c)) := by
  refine ⟨correct_std _ _,correct_std _ _,?_⟩
  intro k hk
  have len : k < (parents E a).length := by
    simpa only [len_col,entries,parents,hc,Option.getD_some,List.length_map] using hk
  have hp := List.getElem?_eq_getElem len
  have l := parent_lt_num src.1 hp
  have mem := mem_colAddrs_of_parents hp
  refine ⟨_,l,(parent_std hc).mpr hp,condition_std v src hc hp,
    (ancestor_std v src hc l).mpr (under_slot src mem hp),?_,?_⟩
  · intro kept
    exact prior_std v src (o := a) le_rfl (by rw [hc];exact here) (fun _ _ => rfl)
      (root_support src hp (kept_std hc hp kept))
  intro r hr anc early
  obtain ⟨o,ho,u⟩ := (ancestor_std v src hc hr).mp anc
  rw [← ColAddr.resolve_num ho] at early ⊢
  exact prior_std v src (by rw [ColAddr.resolve_num ho];exact hr.le)
    (by rw [ColAddr.resolve_num ho];exact v _ _ ho)
    (fun j hj => (ColAddr.resolve_of_resolve_lt ho (by rw [← ColAddr.resolve_num ho];exact hj)).symm)
    (support src (block_mem.mpr ⟨mem,u⟩) hp early (fun e => by
      rw [e,ColAddr.resolve_num ho] at hr;exact (lt_irrefl _ hr).elim))
end
end R5WHistory
