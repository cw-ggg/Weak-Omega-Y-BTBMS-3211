import R5ZFeePath
/-! 晚父中最高真地址与支出段最末的实付父。 -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace R5Z.Fee
open OY OY.Physical OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {A : Table} {b g H : Addr}
    {x q v m i : ℕ} {D : List (Token α)}

/-- C 取不早于 q 的父所收到的最高实际要求，v 为该地址的最后供应父。 -/
structure PeakLate (A : Table) (q x v : ℕ) (b : Addr) : Prop where
  late : q ≤ v
  paid : Pays (col A x) b v
  high : ∀ ⦃j g⦄, q ≤ j → A g j x → g ≤ b

theorem late_exists (u : A g q x) : ∃ v b, PeakLate A q x v b := by
  obtain ⟨b,⟨k,l,y⟩,z⟩ := max_on (s:={h | ∃ j, q ≤ j ∧ A h j x})
    ((A.fits x).finite.subset (fun _ t => ⟨_,t.choose_spec.2⟩)) ⟨g,q,le_rfl,u⟩
  obtain ⟨m,_,v,e⟩ := last_on (P:=fun j => A b j x) ⟨k,Table.lt y,y⟩
  exact ⟨_,_,l.trans (e _ (Table.lt y) y),⟨v,fun ⦃_⦄ b => e _ (Table.lt b) b⟩,
    fun ⦃_ _⦄ p t => z _ ⟨_,p,t⟩⟩

theorem PeakLate.unique {v' : ℕ} (p : PeakLate A q x v b) (t : PeakLate A q x v' g) :
    b = g ∧ v = v' := by
  obtain rfl := le_antisymm (t.high p.late p.paid.1) (p.high t.late t.paid.1)
  exact ⟨rfl,le_antisymm (t.paid.2 p.paid.1) (p.paid.2 t.paid.1)⟩

theorem end_reduce (D : List (Token α)) (s : Token α) : ∃ T, reduce (D ++ [s]) = T ++ [s] := by
  rw [reduce_split]
  obtain ⟨T,r⟩ := credit_suffix (reduce D) [s]
  exact ⟨T,r.symm⟩

variable [OrderBot α] {M : Sheet α} {R : Receipts α}

theorem late_end (p : PeakLate A q x v b) (l : b < H) :
    ∃ L, newRows A q x H = L ++ [(b,v)] := by
  have u : (b,v) ∈ newRows A q x H := List.mem_filter.mpr
    ⟨at_front.mpr ⟨p.paid,l⟩,decide_eq_true p.late⟩
  obtain ⟨L,T,e⟩ := List.append_of_mem u
  have o : (newRows A q x H).Pairwise Asc := ((rows_asc A x).filter _).filter _
  rw [e] at o
  cases T with
  | nil => exact ⟨_,e⟩
  | cons t T =>
    have v := (List.pairwise_cons.mp (List.pairwise_append.mp o).2.1).1 _ List.mem_cons_self
    have w : t ∈ newRows A q x H := by rw [e];simp
    obtain ⟨a,z⟩ := List.mem_filter.mp w
    exact (v.not_ge (p.high (of_decide_eq_true z) (at_front.mp a).1.1)).elim

theorem terminal (p : PeakLate A q x v b) (k : LastPaid A x m H) (z : 0 < H.deg) (w : m < q)
    (d : Desc (R.owed x m H)) (u : (R.atRow x H).valid (R.name x) H.deg) :
    ∃ T, later q (total R A x) = T ++ [tag v (chargedRow R.toSheet A x b)] := by
  have e := desc_from_head d (Advance.due_ne _ (R.pos _) u _) w
  have l := ceiling_of_paid k.paid w p.late p.paid.1
  rw [total_eq R k z,later_credit (reduce_desc _) e,later_reduce (front_order _ _ _ _),
    later,frontSlots,List.filter_map]
  change ∃ T, reduce (markedRows R.toSheet A x (newRows A q x H)) = T ++ _
  obtain ⟨L,y⟩ := late_end p l
  rw [y,markedRows,List.map_append,List.map_singleton]
  obtain ⟨_,t⟩ := end_reduce (markedRows R.toSheet A x L) (tag v (chargedRow R.toSheet A x b))
  exact ⟨_,t⟩
end
end R5Z.Fee
