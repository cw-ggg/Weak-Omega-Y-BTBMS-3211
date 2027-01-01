import R5ZRenameBTMono

/-! 正父、非空查询的局部比较足以将所有强列付款界于首材料。 -/
set_option maxHeartbeats 1900000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTAdmit
open R5ZBTMaterial
open R5WReselectReview (Cut)
variable {A d E : Forest} {a o c : ColAddr} {k p i : ℕ} {x y : Cut}

def PaidCuts (E : Forest) := ∀ {c o : ColAddr} {k p : ℕ},
  0 < k → 0 < p → IsUpward E c k p → Along E c k p → c.resolve 0 p = some o →
  suffix E c k < shift p (c.num 0-p) (suffix E o (pos (row E o) (query E c k)))

theorem cuts (b : Local d) (e : x.val.val = rootBT) :
    PaidCuts (adjoin x.val.val d) := by
  rw [e]
  intro c o k p hk hp up path res
  have h : Present rootBT := by decide
  rcases side rootBT c with l|⟨a,rfl⟩
  · obtain ⟨π,j⟩ := c
    have m := (isUpward_iff_parents_D7.mp up).1
    rw [Tree.mem_colAddrs_iff,l.col] at m
    cases π with
    | nil =>
      change j < 1 at l
      have t := ColAddr.resolve_lt res
      rw [show (⟨[],j⟩ : ColAddr).num 0 = j from outer_num _] at t;omega
    | cons v π =>
      obtain ⟨i,j⟩ := v
      change i < 1 at l
      obtain rfl : i = 0 := by omega
      simp [rootBT,colAt_node_cons] at m
  obtain ⟨q,rfl,ch⟩ := lower_along h b.1.1 (fun _ => hk.ne') path
  cases q with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ i =>
    have lt := ColAddr.resolve_lt res
    rw [spot_eq h,(ren_ord _).lt_iff_lt] at lt
    obtain ⟨v,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a i).mpr ⟨by omega,by omega⟩)
    rw [ren_pos h] at res
    obtain rfl := Option.some.inj (res.symm.trans (spot_resolve rootBT r))
    exact (test_at h ((spot_mem _ _ _).mp (isUpward_iff_parents_D7.mp up).1) r).mp
      (b.2 up (fun f => (hk.ne' f).elim) ch r)

/-! 以下把 R5ZBTMaterialSender 中唯一调用 native_cut 的位置限制在正号。 -/
variable {r j : ℕ}
theorem paid_step (std : InL E) (test : PaidCuts E)
    (x : ∀ i o, r ≤ i → c.resolve 0 i = some o → Earlier E r o)
    (l : r ≤ p) (h : (parents E c)[k]? = some p) (t : (parents E c)[k+1]? = some i)
    (v : i < r) : Earlier E r c := by
  have g := std.2.2.2.1 _ (mem_colAddrs_of_parents t) _ _ t
  have y := to_along g rfl
  have b : cutStart E c (k+1) = p := by simp [cutStart,h]
  rw [b] at y
  have n := (List.getElem?_eq_some_iff.mp t).1
  obtain ⟨rfl,u,j,o,a,z,q,path,e,w⟩ := returns_old std x
    (query_nonempty (by omega) n.le) l y v
  obtain ⟨k',d,ds,f⟩ := bare_query (by omega) n.le u
  have up : IsUpward E c (k+1) j := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents t,n.le,fun i s => (Option.some.inj (s.symm.trans t)).trans_lt (v.trans_le q)⟩
  rw [← b] at path
  have pp := test (by omega) (by omega) up (of_along rfl path) z
  have pw : pos (row E o) (query E c (k+1)) = 1 := by
    rw [u,row,R5Z.Phys.raw,e];change cursor [Tree.empty,Tree.empty] unitQ = 1
    simp [cursor,unitQ,cursor_nil_right]
  rw [suffix,suffix,pw,R5Z.Phys.raw,f,R5Z.Phys.raw,e,Option.getD_some,Option.getD_some,k',
    List.drop_succ_cons,List.drop_zero,pair,List.drop_succ_cons,List.drop_zero,ker_shift_node,
    List.map_cons,show Tree.mapCol (shiftVal j (c.num 0-j)) lowRoot = lowRoot by
      simp [lowRoot,treeMapCol_eq_map,shiftVal,show ¬j ≤ 0 by omega,Tree.empty,Tree.map,Tree.mapCols],board_lt] at pp
  have low : tokens lowRoot ≤ tokens ds := by
    rw [parents,f,k',Option.getD_some,List.map_cons,List.getElem?_cons_succ] at t
    cases ds with
    | nil => contradiction
    | cons a ds =>
      obtain ⟨p,H⟩ := a
      obtain rfl := Option.some.inj (show some p = some 0 from t)
      cases H with
      | node xs => cases xs with
        | nil => exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))
        | cons => exact le_of_lt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,by rfl⟩)))
  obtain ⟨eq,le⟩ := (List.cons_lt_cons_iff.mp pp).resolve_left low.not_gt
  obtain rfl := tokens_inj eq
  refine .inr ⟨d,f,le_trans ?_ w⟩
  have lt := ColAddr.resolve_lt z
  unfold mat;rw [ColAddr.resolve_num z]
  apply transfer lt.le;rw [after,after,ker_shift_node,board_lt];exact le

theorem paid_all (std : InL E) (test : PaidCuts E) (first : (parents E c)[0]? = some p) (l : r ≤ p)
    (x : ∀ i o, r ≤ i → c.resolve 0 i = some o → Earlier E r o) : Earlier E r c := by
  by_cases fee : ∃ a, E.colAt c = some (pair a) ∧ mat E c ≤ mat E (outer r)
  · exact .inr fee
  left;intro i m
  obtain ⟨k,g⟩ := List.mem_iff_getElem?.mp m;clear m
  induction k generalizing i with
  | zero => rwa [← Option.some.inj (first.symm.trans g)]
  | succ k ih =>
    have h := List.getElem?_eq_getElem (l:=parents E c) (i:=k) (by have := (List.getElem?_eq_some_iff.mp g).1;omega)
    by_contra! b;exact b.not_ge ((paid_step std test x (ih _ h) h g b).resolve_right fee i (List.mem_of_getElem? g))
end R5ZRenameBT
