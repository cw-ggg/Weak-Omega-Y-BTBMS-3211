import R5ZHistEntrySurface
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

/-- §2 条件 B 的比较式。严格询问沿 g 走到最后发送者。 -/
def PathB (E : Forest) : Prop := ∀ (c : ColAddr) k p o, query E c k ≠ [] → IsUpward E c k p →
    GPath E c (query E c k) (cutStart E c k) p → c.resolve 0 p = some o →
    tokens ((Phys.row E c).drop k) ≤ tokens (rest (Phys.row E o) (query E c k))

theorem PathB.after (path : Roads E) (sorted : Ordered E) (h : PathB E) : AfterFirst E := by
  intro r o x a src num edge pos
  have v := same_native src num
  have n := sorted r
  rw [v] at n
  have t : Earlier (x+1) a := by
    have y := early_row path.1 num
    rw [raw,src,Option.getD_some] at y;exact y
  obtain ⟨R,f,l⟩ := split_bill t n
  let Q := firstBill x a
  have le : 1 ≤ Q.length := List.length_pos_iff.mpr pos
  have k := Nat.sub_add_cancel le
  have pay : (parents E r)[Q.length-1]? = some x := by
    rw [← parent_row,v,f]
    exact bill_at _ _ _ (by change Q.length-1 < Q.length;omega)
  have up : IsUpward E r (Q.length-1+1) x := by
    refine isUpward_iff_parents_D7.mpr ⟨mem_colAddrs_of_parents pay,(List.getElem?_eq_some_iff.mp pay).1,?_⟩
    intro q m
    have len : (bill x (firstBill x a)).length = Q.length := List.length_map _
    rw [← parent_row,v,f,PhysBT.parent,k,← len,List.getElem?_append_right le_rfl,Nat.sub_self] at m
    obtain ⟨u,g,rfl⟩ := Option.map_eq_some_iff.mp m
    exact l _ (List.mem_of_getElem? g)
  have y := h _ _ _ _ (query_pos pay) up (by simp [cutStart,pay];exact .refl) edge
  have amt : query E r Q.length = Q := by
    rw [query,v,f,cutQuery,keys_append,keys_bill]
    change nu ((Q ++ _).take Q.length) = _
    rw [List.take_left,nu_of_noninc (first_sorted n)]
  rw [k,amt,v] at y;exact y

theorem giveEarlier (path : Roads E) (st : StackAt E o A) (l : z < A.length)
    (send : BT.g (PhysBT.read A z) s = some x) : x < z := by
  obtain ⟨u,m,rfl⟩ := Option.map_eq_some_iff.mp send
  have a := List.mem_of_mem_drop (List.mem_of_mem_head? m)
  change u ∈ PhysBT.read A z at a
  rw [PhysBT.read,PhysBT.row,priceRow] at a
  obtain ⟨_,y,rfl⟩ := List.mem_map.mp a
  obtain ⟨t,f,g⟩ := st.slot z l
  rw [g] at y
  exact early_row (o := t) path.1 (ColAddr.resolve_num f) _ y

theorem PathB.switch (path : Roads E) (h : PathB E) (st : StackAt E o A) (get : E.colAt o = some b)
    (m : (p,F) ∈ b) : HistRun.Switch A.length (A.length+1) F := by
  intro B c H v i q y lt u
  obtain ⟨r,t,g⟩ := inner_address st get m v
  have eq : priceRow (A.length+1+B.length) c = Phys.row E r := by
    rw [← t.equation g,List.length_append,List.length_append,List.length_singleton]
  rw [eq,parent_row] at y u
  have w := earlierAt path y u
  cases w with
  | refl => omega
  | @tail j _ back send =>
    obtain ⟨a,res,pay⟩ := (read_edge _ _ _ _ _).mp send
    have l := (ColAddr.resolve_lt res).trans_eq t.len.symm
    rw [← t.earlier res] at pay
    have d := giveEarlier path t l pay
    have up : IsUpward E r (i+1) j := by
      refine isUpward_iff_parents_D7.mpr ⟨mem_colAddrs_of_parents y,(List.getElem?_eq_some_iff.mp y).1,?_⟩
      intro z e;rw [u] at e;exact (Option.some.inj e) ▸ d
    have bound := h _ _ _ _ (query_pos y) up (by simp [cutStart,y];exact back) res
    rw [← t.earlier res] at bound
    rw [List.length_append,List.length_append,List.length_singleton] at l
    let n := j-(A.length+1)
    have l0 : n < B.length := by omega
    have e := List.getElem?_eq_getElem l0
    refine ⟨B.take n,B[n],B.drop (n+1),split_get e,?_⟩
    have k : PhysBT.read (A ++ [b] ++ B) j = priceRow (A.length+1+(B.take n).length) B[n] := by
      rw [PhysBT.read,List.getElem?_append_right (by simp;omega),List.length_append,List.length_singleton,e,
        List.length_take,min_eq_left l0.le,show A.length+1+n=j by omega];rfl
    rw [k,Phys.query,← eq] at pay bound
    exact ⟨pay,bound⟩
end R5Z.HistEntry
