import R5ZHistLocalActual
/-! 初表的等额余串由原生比较直接得到，仅留下首段数额界。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem native_rest {r : ColAddr} (std : IsStd E) (src : E.colAt r = some a) (num : r.num 0 = x+1)
    (edge : r.resolve 0 x = some o) (pos : firstBill x a ≠ []) :
    tokens ((priceRow (x+1) a).drop (firstBill x a).length) ≤ tokens (rest (Phys.row E o) (firstBill x a)) := by
  have v := same_native src num
  have n := native_order std r
  rw [v] at n
  have t : Earlier (x+1) a := by
    have y := early_row (std_inL std).1 num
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
  have y := (native_exit std (query_pos pay) up (by simp [cutStart,pay];exact .refl) edge).weak
  have amt : query E r Q.length = Q := by
    rw [query,v,f,cutQuery,keys_append,keys_bill]
    change nu ((Q ++ _).take Q.length) = _
    rw [List.take_left,nu_of_noninc (first_sorted n)]
  rw [k,amt,v] at y;exact y

theorem native_receipt (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (adj : D.cols <+: follow E o) : Receipt A.length b D := by
  intro i m a e f
  obtain ⟨T,h⟩ := List.head?_eq_some_iff.mp e
  obtain ⟨U,g⟩ := adj
  rw [h,List.cons_append] at g
  obtain ⟨y,t0,p,u,_⟩ := follow_place (B := []) st get g.symm
  have num : y.num 0 = A.length+1 := by rw [← t0.len];simp
  rw [← same_native get st.len.symm]
  refine native_rest std p num u ?_
  have l : i < (keys (priceRow A.length b)).length := by rw [keys_length];exact (mark_spec m).1
  rw [f];exact ((nil_le_list _).trans_lt (cutQuery_lt_succ _ l)).ne'

def Caps (A R : Stack) := ∀ P c T, R = P ++ c::T → Public (A ++ P ++ [c]) (A ++ P).length →
    ActualCap (A ++ P).length c (forest T)

theorem native_ceilings (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (cap : Caps (A ++ [b]) (Phys.body E o).cols) : Ceilings (A ++ [b]) (Phys.body E o).cols := by
  intro P c T e pub
  have rows := native_fit std st get
  rw [← unpack (Phys.body E o),e] at rows
  have r := (fit_cons.mp (fit_append.mp rows).2).2.2
  rw [← show (A ++ [b] ++ P).length = A.length+1+P.length by simp;omega] at r
  apply upper_of_checks (cap _ _ _ e pub) _ r pub
  intro i m a y eq
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp y
  have sub : (Phys.body E o).cols <+: follow E o := List.takeWhile_prefix _
  obtain ⟨R,f⟩ := sub
  rw [e,List.append_assoc,List.cons_append,List.cons_append,← List.singleton_append,← List.append_assoc] at f
  obtain ⟨d,t,g,_⟩ := follow_place st get f.symm
  rw [← List.append_assoc] at t
  obtain ⟨y,r0,r1,r2⟩ := native_visible (B := A ++ [b] ++ P) (a := c) (R := []) t rfl
  have num : d.num 0 = (A ++ [b] ++ P).length+1 := by rw [← t.len,List.length_append,List.length_singleton]
  rw [← same_native r1 r2]
  refine native_rest std g num r0 ?_
  have l : i < (keys (priceRow (A ++ [b] ++ P).length c)).length := by rw [keys_length];exact (mark_spec m).1
  rw [eq];exact ((nil_le_list _).trans_lt (cutQuery_lt_succ _ l)).ne'

end R5Z.HistLocal
