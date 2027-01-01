import R5ZBTMaterialAttain

/-! 从查询等于一裸识别前段，沿旧零付款的最后发送者比较材料。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {r p i n j k : ℕ} {a : Column} {E F d : Forest} {c o : ColAddr} {W : List Key}

abbrev pair (p : ℕ) : Column := (p,.empty) :: lowRoot
abbrev mat (E : Forest) (c : ColAddr) := material (c.num 0) (after E c)

theorem transfer (e : i ≤ j) (t : F < shift i (j-i) E) : material j F ≤ material i E := by
  rw [material,material,rooted_le,remove_le]
  have z := gap_comp (x:=0) (u:=i) (z:=i) (j-i) (by omega) le_rfl (removeBase i E)
  rw [Nat.sub_zero,Nat.add_sub_of_le e,Nat.sub_zero] at z
  rw [← z];exact t.le.trans (shift_le_shift_D3 _ _ (remove_le.mp le_rfl))

theorem zero_send (ne : W ≠ []) (a : E.colAt o = some (pair p)) (t : g (row E o) W = some i) :
    i = 0 ∧ W = unitQ := by
  have eq : keys (row E o) = [Tree.empty,Tree.empty] := by rw [row,R5Z.Phys.raw,a];rfl
  have v : parents E o = [p,0] := by rw [parents,a];rfl
  rw [read_g,pos,eq,v] at t
  have low (x : Key) : Tree.empty ≤ x := by
    cases x with
    | node cs => cases cs with
      | nil => exact le_rfl
      | cons => exact le_of_lt (by rfl)
  obtain ⟨x,v,rfl⟩ := List.exists_cons_of_ne_nil ne
  rcases (low x).eq_or_lt with rfl|l
  · cases v with
    | nil =>
      rw [show cursor [Tree.empty,Tree.empty] [Tree.empty] = 1 by simp [cursor,cursor_nil_right]] at t
      exact ⟨(Option.some.inj t).symm,rfl⟩
    | cons y ys => rcases (low y).eq_or_lt with rfl|s <;> simp [cursor, *] at t
  simp [cursor,l] at t

theorem bare_query (n : 0 < k) (h : k ≤ (parents E c).length) (u : query E c k = unitQ) :
    k = 1 ∧ ∃ p v, E.colAt c = some ((p,Tree.empty) :: v) := by
  obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp (show (E.colAt c).isSome by
    cases t : E.colAt c <;> simp [parents,t] at h ⊢;omega)
  rw [query,cutQuery] at u
  have y : ((keys (row E c)).take k).length = k := by
    simp [keys,row,R5Z.Phys.raw,priceRow,parents,e] at h ⊢;exact h
  have z : k = 1 := by
    generalize (keys (row E c)).take k = ds at u y
    obtain ⟨v,x,t⟩ := (List.eq_nil_or_concat ds).resolve_left (by intro l;rw [l] at y;simp at y;omega)
    rw [t,List.concat_eq_append,nu_append_singleton] at u
    have g := (lt_nuStep (nu_noninc v) x).trans_eq u
    have r : nu v = [] := by
      cases eq : nu v with
      | nil => rfl
      | cons a as =>
        rw [eq] at g
        have l := (List.cons_lt_cons_iff.mp g).resolve_right (fun k => List.not_lt_nil _ k.2)
        cases a with
        | node cs => cases cs with
          | nil => exact (lt_irrefl _ l).elim
          | cons => exact (lt_asymm l (by rfl)).elim
    have v0 : v = [] := by
      by_contra b;obtain ⟨t,a,k⟩ := (List.eq_nil_or_concat v).resolve_left b
      rw [k,List.concat_eq_append,nu_append_singleton,nuStep] at r;simp at r
    rw [t,v0] at y;exact y.symm
  subst k
  cases a with
  | nil => simp [parents,e] at h
  | cons x xs =>
    obtain ⟨p,H⟩ := x
    rw [row,R5Z.Phys.raw,e] at u
    have f : H = Tree.empty := relKey_injective (c.num 0) (List.cons.inj u).1
    subst H;exact ⟨rfl,_,_,e⟩

def Earlier (E : Forest) (r : ℕ) (c : ColAddr) :=
  (∀ i ∈ parents E c, r ≤ i) ∨ ∃ p, E.colAt c = some (pair p) ∧ mat E c ≤ mat E (outer r)

theorem returns_old (ok : InL E) (x : ∀ i o, r ≤ i → c.resolve 0 i = some o → Earlier E r o)
    (ne : W ≠ []) (h : r ≤ p) (path : GPath E c W p j) (t : j < r) :
    j = 0 ∧ W = unitQ ∧ ∃ i o a, c.resolve 0 i = some o ∧ r ≤ i ∧ GPath E c W p i ∧
    E.colAt o = some (pair a) ∧ mat E o ≤ mat E (outer r) := by
  induction path with
  | refl => omega
  | @tail i j g e ih =>
    have l : r ≤ i := by
      by_contra! v
      obtain ⟨rfl,_⟩ := ih v
      exact (Nat.not_lt_zero _ (edge_lt ok.1 e)).elim
    obtain ⟨o,u,f⟩ := (read_edge _ _ _ _ _).mp e
    rcases x _ _ l u with b|⟨a,v,k⟩
    · rw [read_g] at f;exact (t.not_ge (b j (List.mem_of_getElem? f))).elim
    obtain ⟨b,d⟩ := zero_send ne v f;exact ⟨b,d,_,_,_,u,l,g,v,k⟩

theorem earlier_step (std : IsStd E)
    (x : ∀ i o, r ≤ i → c.resolve 0 i = some o → Earlier E r o)
    (l : r ≤ p) (h : (parents E c)[k]? = some p) (t : (parents E c)[k+1]? = some i)
    (v : i < r) : Earlier E r c := by
  have g := (std_inL std).2.2.2.1 _ (mem_colAddrs_of_parents t) _ _ t
  have y := to_along g rfl
  have b : cutStart E c (k+1) = p := by simp [cutStart,h]
  rw [b] at y
  have n := (List.getElem?_eq_some_iff.mp t).1
  obtain ⟨rfl,u,j,o,a,z,q,path,e,w⟩ := returns_old (std_inL std) x
    (query_nonempty (by omega) n.le) l y v
  obtain ⟨k',d,ds,f⟩ := bare_query (by omega) n.le u
  have up : IsUpward E c (k+1) j := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents t,n.le,fun i s => (Option.some.inj (s.symm.trans t)).trans_lt (v.trans_le q)⟩
  rw [← b] at path
  have pp := native_cut std up (fun h => by omega) (of_along rfl path) z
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

theorem earlier_all (std : IsStd E) (first : (parents E c)[0]? = some p) (l : r ≤ p)
    (x : ∀ i o, r ≤ i → c.resolve 0 i = some o → Earlier E r o) : Earlier E r c := by
  by_cases fee : ∃ a, E.colAt c = some (pair a) ∧ mat E c ≤ mat E (outer r)
  · exact .inr fee
  left;intro i m
  obtain ⟨k,g⟩ := List.mem_iff_getElem?.mp m;clear m
  induction k generalizing i with
  | zero => rwa [← Option.some.inj (first.symm.trans g)]
  | succ k ih =>
    have h := List.getElem?_eq_getElem (l:=parents E c) (i:=k) (by have := (List.getElem?_eq_some_iff.mp g).1;omega)
    by_contra! b;exact b.not_ge ((earlier_step std x (ih _ h) h g b).resolve_right fee i (List.mem_of_getElem? g))
end R5ZBTMaterial
