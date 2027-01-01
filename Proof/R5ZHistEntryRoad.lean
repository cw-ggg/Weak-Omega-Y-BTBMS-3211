import R5ZHistEntryAddress
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- 只保留 §2 的可见性、附高首父、列序和路径，不取宿主返回严格界。 -/
def Roads (E : Forest) : Prop := CondV E ∧ CondI E ∧ CondH E ∧ CondA E

theorem Roads.first {r : ColAddr} (h : Roads E) (pay : (parents E r)[k]? = some p) :
    ∃ q, (parents E r)[0]? = some q ∧ Base E r q p := by
  induction k generalizing p with
  | zero => exact ⟨p,pay,.refl⟩
  | succ k ih =>
    have lt := (List.getElem?_eq_some_iff.mp pay).1
    have prev := List.getElem?_eq_getElem (l := parents E r) (i := k) (by omega)
    obtain ⟨q,g,s⟩ := ih prev
    have t := h.2.2.2 r (mem_colAddrs_of_parents pay) _ _ pay
    simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,prev,Option.getD_some] at t
    exact ⟨q,g,s.trans (spx_path_nil h.1 h.2.2.2 (cutQuery_noninc _ _) t)⟩

theorem Roads.span {r o : ColAddr} (h : Roads E) (pay : (parents E r)[k]? = some p)
    (lt : p < x) (res : r.resolve 0 x = some o) : ∃ q, (parents E o)[0]? = some q ∧ p ≤ q := by
  obtain ⟨q,g,s⟩ := h.first pay
  have t := h.2.2.2 r (mem_colAddrs_of_parents g) _ _ g
  simp only [if_true,cutQuery_zero] at t
  have z := ColAddr.resolve_lt res
  have down : ∀ m i : ℕ, i + m = r.num 0 - 1 → p ≤ i → Base E r i p := by
    intro m
    induction m with
    | zero => intro i e _;rw [show i = r.num 0 - 1 by omega];exact t.trans s
    | succ m ih =>
      intro i e le
      obtain ⟨y,b,u⟩ := (ih (i+1) (by omega) (by omega)).cases_head.resolve_left (by omega)
      have v := spx_edge_nil h.1 h.2.2.2 b
      rw [Nat.add_sub_cancel] at v;exact v.trans u
  obtain ⟨a,⟨u,ru,y⟩,v⟩ := (down (r.num 0-1-x) x (by omega) lt.le).cases_head.resolve_left lt.ne'
  obtain rfl := Option.some.inj (res.symm.trans ru)
  rw [Scan.resp_eq_parents,cursor_nil_right] at y
  exact ⟨a,y,path_le h.1 v⟩

theorem Roads.slot {o : ColAddr} (h : Roads E) (st : StackAt E o (A ++ B)) (get : E.colAt o = some c)
    (head : (B ++ [c]).head? = some a) (pay : paysFirst a p) (m : (q,F) ∈ c) : q ≤ p ∨ A.length ≤ q := by
  by_cases le : A.length ≤ q
  · exact .inr le
  left
  obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp m
  have paid : (parents E o)[i]? = some q := by
    rw [← parent_row,same_native get rfl,PhysBT.parent,priceRow,List.getElem?_map,r];rfl
  cases B with
  | nil =>
    obtain rfl := Option.some.inj head
    have f : (parents E o)[0]? = some p := by rw [← parent_row,same_native get rfl];exact (first_parent _).mpr pay
    obtain ⟨u,m,v⟩ := h.first paid
    exact (path_le h.1 v).trans_eq (Option.some.inj (m.symm.trans f))
  | cons d B =>
    obtain rfl := Option.some.inj head
    obtain ⟨w,res,t⟩ := st.slot A.length (by simp)
    rw [List.getElem?_append_right le_rfl,Nat.sub_self] at t
    obtain ⟨j,f,l⟩ := h.span paid (lt_of_not_ge le) res
    rw [← parent_row,same_native t.symm rfl,first_parent] at f
    exact l.trans_eq (Option.some.inj (f.symm.trans pay))

/-- 只用入口路径条件，不取标准表的同出口严格界。 -/
theorem Roads.order {o : ColAddr} (h : Roads E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Orderly (A.length+1) (Phys.body E o) := by
  intro P a T eq p f
  rw [← List.length_singleton (a := b),← List.length_append,← List.length_append]
  intro B c H v q F m
  have sub : P ++ (forest (a::T)).cols <+: (Phys.body E o).cols := by rw [eq];exact List.prefix_refl _
  have v' := v
  rw [List.length_append] at v'
  obtain ⟨_,k,_⟩ := in_segment sub v'
  obtain ⟨_,u,g,_⟩ := actual_place st get (List.prefix_refl _) k
  rw [← List.append_assoc] at u
  apply h.slot u g _ f m
  rcases v.cases' with ⟨R,r,_⟩|⟨R,d,U,z,G,W,r,_,_,rfl⟩
  · cases B <;> exact congrArg List.head? r.symm
  cases R <;> exact congrArg List.head? r.symm

end R5Z.HistEntry
