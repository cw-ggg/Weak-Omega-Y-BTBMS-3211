import R5ZHistLocalAttach
/-! 单裸起首时，所有非空严格询问都无法从更晚位置转向宿主。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem one_min {Q : List Key} (ne : Q ≠ []) : [Tree.empty] ≤ Q := by
  cases Q with
  | nil => contradiction
  | cons a Q =>
    have bot : Tree.empty ≤ a := by
      cases a with
      | node C => cases C with
        | nil => exact le_rfl
        | cons => exact le_of_lt (by rfl)
    exact OY.consLe.mpr (bot.lt_or_eq.imp_right (fun e => ⟨e,nil_le_list _⟩))

theorem one_bound (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b)
    (head : F.cols.head? = some [(A.length,Tree.empty)]) (v : Place (A.length+1) F B c G)
    (pay : PhysBT.parent (priceRow (A.length+1+B.length) c) i = some A.length) :
    due (priceRow (A.length+1+B.length) c) i ≤ [Tree.empty] := by
  obtain ⟨a,y,k⟩ := anchored std st get m v pay
  obtain rfl := Option.some.inj (y.symm.trans head)
  exact k.trans_eq (by simp [firstBill,priceRow,keys];rfl)

theorem one_index {r : Row Key} (pay : PhysBT.parent r i = some x) (k : due r i ≤ [Tree.empty]) : i = 0 := by
  obtain ⟨_,y,_⟩ := Option.map_eq_some_iff.mp pay
  have l := (List.getElem?_eq_some_iff.mp y).1
  rw [← keys_length] at l
  by_contra ne
  have a := (cutQuery_lt_succ (keys r) (show 0 < (keys r).length by omega))
  have t := one_min (show cutQuery (keys r) 1 ≠ [] from (cutQuery_zero (keys r) ▸ a).ne')
  exact t.not_gt ((cutQuery_strictMono (show 1 < i+1 by omega) l).trans_le k)

theorem g_price {r : Row Key} (n : Noninc Q) (s : BT.g r Q = some x) :
    ∃ j, PhysBT.parent r j = some x ∧ Q < due r j := by
  rw [BT.g,rest,List.head?_drop] at s
  refine ⟨_,s,(cursor_spec _ _ n).2 ?_⟩
  obtain ⟨_,t,_⟩ := Option.map_eq_some_iff.mp s
  rw [keys_length];exact (List.getElem?_eq_some_iff.mp t).1

theorem g_above {y : ColAddr} (st : StackAt E y A)
    (reach : ∀ z, x < z → z < A.length → ∀ j q, PhysBT.parent (PhysBT.read A z) j = some q →
      x ≤ q ∧ (x = q → due (PhysBT.read A z) j ≤ [Tree.empty]))
    (n : Noninc Q) (pos : Q ≠ []) (start : x < p) (f : GPath E y Q p q) : x < q := by
  induction f with
  | refl => exact start
  | @tail i j _ edge ih =>
    obtain ⟨r,res,send⟩ := (read_edge _ _ _ _ _).mp edge
    rw [← st.earlier res] at send
    obtain ⟨l,k,v⟩ := g_price n send
    obtain ⟨le,u⟩ := reach _ ih ((ColAddr.resolve_lt res).trans_eq st.len.symm) _ _ k
    exact le.lt_of_ne (fun e => (one_min pos).not_gt (v.trans_le (u e)))

theorem prior_g {y : ColAddr} (std : IsStd E) (first : (parents E y)[i]? = some p)
    (last : (parents E y)[i+1]? = some q) : GPath E y (query E y (i+1)) p q := by
  have a := (std_inL std).2.2.2.1 y (mem_colAddrs_of_parents first) _ _ last
  rw [query_eq] at a
  have start : cutStart E y (i+1) = p := by simp [cutStart,first]
  change GPath E y (query E y (i+1)) (cutStart E y (i+1)) q at a
  rw [start] at a;exact a

end R5Z.HistLocal
