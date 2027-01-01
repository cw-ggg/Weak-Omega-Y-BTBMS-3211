import R5ZHistGrowthZero
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

/-- 对任意实栈，从父号的先序区间推出首列首父对后续所有早号的约束。 -/
theorem span_slot {o : ColAddr} (h : InL E) (st : StackAt E o (A ++ B)) (get : E.colAt o = some c)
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
    exact parent_order h f paid (Nat.zero_le _)
  | cons d B =>
    obtain rfl := Option.some.inj head
    obtain ⟨w,res,t⟩ := st.slot A.length (by simp)
    rw [List.getElem?_append_right le_rfl,Nat.sub_self] at t
    have z : cutStart E o (i+1) = q := by simp [cutStart,paid]
    obtain ⟨j,f,l⟩ := Phys.span (W := []) h (Nat.succ_pos i)
      (List.getElem?_eq_some_iff.mp paid).1 (by rw [z]) (lt_of_not_ge le) res
    rw [← parent_row,same_native t.symm rfl,first_parent] at f
    exact l.trans_eq (Option.some.inj (f.symm.trans pay))

/-- 只用入口路径条件，不取标准表的同出口严格界。 -/
theorem path_order {o : ColAddr} (h : InL E) (st : StackAt E o A) (get : E.colAt o = some b) :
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
  apply span_slot h u g _ f m
  rcases v.cases' with ⟨R,r,_⟩|⟨R,d,U,z,G,W,r,_,_,rfl⟩
  · cases B <;> exact congrArg List.head? r.symm
  cases R <;> exact congrArg List.head? r.symm

/-- 只要本根实付上限已在，后段只有最低回复的高额穿越可自动处理。 -/
theorem passing_min (h : Start A b D) (s : Store A b D) (low : Under A b D)
    (endpt : ∀ B c H i, Place (A ++ [b]).length D B c H → Exit (A ++ [b] ++ B) c i A.length →
      two < due (priceRow (A ++ [b] ++ B).length c) i → ∀ p,
      PhysBT.parent (priceRow (A ++ [b] ++ B).length c) 0 = some p → A.length < p →
      Cleared (priceRow A.length b) (due (priceRow (A ++ [b] ++ B).length c) i) ∧
      H ≤ forest (closeLevel (A ++ [b] ++ B).length c)) : Passing A b D := by
  intro B c H i v e p f l t
  rcases le_or_gt (due (priceRow (A ++ [b] ++ B).length c) i) two with y|y
  · exact low _ _ _ _ v e y p f l t
  obtain ⟨r,u⟩ := endpt B c H i v e y p f t.lt
  have act := (Agree.refl _).public_tail (by simp : A.length < (A ++ [b]).length) h.host.active D.cols
  rw [List.append_assoc,List.singleton_append] at act
  have cap := closed_here h.low act
  rw [unpack] at cap
  exact clear_terminal h.host.ear cap s.root (by simpa using h.entry.fit.2)
    v ⟨e,y,r⟩ u

end R5Z.HistGrowth
