import R5ZFeeShadowRows
/-! 真实收费行按较低正次切开。非末时单付整次再取后缀，终止时只在本处求结余。 -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {H h g b : Addr} {x i q d j v m r n : ℕ} {α : Type} [LinearOrder α] [OrderBot α]

theorem through_high (p : Pays (col A x) g m) (l : b < g) :
    (rows A x).filter (overRow b) = insideRows A x b g ++ (g,m)::(rows A x).filter (overRow g) := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply ((rows_asc A x).filter _).eq_of_mem_iff
  · refine List.pairwise_append.mpr ⟨(rows_asc _ _).filter _,List.pairwise_cons.mpr ⟨?_,(rows_asc _ _).filter _⟩,?_⟩
    · intro y z; exact of_decide_eq_true (List.mem_filter.mp z).2
    intro a t u k
    have y := (inside_iff.mp t).2.2
    rcases List.mem_cons.mp k with rfl|v
    · exact y
    exact y.trans (of_decide_eq_true (List.mem_filter.mp v).2)
  rintro ⟨h,i⟩
  simp only [List.mem_append,List.mem_cons,inside_iff,List.mem_filter,mem_rows,overRow,decide_eq_true_eq]
  constructor
  · rintro ⟨v,k⟩
    rcases lt_trichotomy h g with z|rfl|z
    · exact .inl ⟨v,k,z⟩
    · exact .inr (.inl (Prod.ext rfl (le_antisymm (p.2 v.1) (v.2 p.1))))
    exact .inr (.inr ⟨v,z⟩)
  rintro (⟨u,t,_⟩|e|⟨u,t⟩)
  · exact ⟨u,t⟩
  · cases e;exact ⟨p,l⟩
  exact ⟨u,l.trans t⟩

theorem high_stop (R : Receipts α) (k : LastPaid A x m g) (t : 0 < g.deg) (l : b < g) :
    laterCharge R A x (b < ·) = credit (insideBill R.toSheet A x b g) (R.owed x m g) := by
  have e : (rows A x).filter (overRow g) = [] := List.filter_eq_nil_iff.mpr (fun a v =>
    fun h => (k.high (mem_rows.mp v).1).not_gt (of_decide_eq_true h))
  rw [more_paid _ k l,through_high k.paid l,e,account,List.flatMap_append,ending,if_neg t.ne']
  simp only [List.flatMap_cons,List.flatMap_nil,posted,k,if_true,t.ne',if_false,List.map_nil,
    List.append_nil];rfl

theorem high_turn (R : Receipts α) (k : Pays (col A x) g m) (t : 0 < g.deg) (l : b < g)
    (u : Continued A x g) :
    laterCharge R A x (b < ·) = credit (insideBill R.toSheet A x b g)
      (credit [mark m (pureFee g.deg)] (laterCharge R A x (g < ·))) := by
  obtain ⟨i,h,w,y⟩ := u
  obtain ⟨j,H,p,z⟩ := lastPaid y
  have v := w.trans_le z
  have n : ¬ LastPaid A x m g := fun a => w.not_ge (a.high y)
  rw [more_paid _ p (l.trans v),more_paid _ p v,through_high k l,insideBill,account,account,account,
    List.flatMap_append,reduce_split,credit_assoc (reduce_desc _),List.flatMap_cons,posted,if_neg n,
    Sheet.nominal,if_neg t.ne',List.map_singleton,List.singleton_append,reduce,credit_assoc (by simp [OY.Desc])]
end
end R5Z.Fee
