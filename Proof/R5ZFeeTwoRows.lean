import R5ZFeeAnchors
/-! 一张相对头的公用列，按真实收费行去掉前两位正好是越过 B 的筛子。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {H h g b : Addr} {x q d j v m r n : ℕ} {α : Type} [LinearOrder α] [OrderBot α]

theorem pays_at (a : A h m x) : ∃ i, Pays (col A x) h i := by
  obtain ⟨i,_,v,b⟩ := last_on (P:=col A x h) ⟨m,Table.lt a,a⟩
  exact ⟨i,v,fun ⦃_⦄ k => b _ (Table.lt k) k⟩

theorem Anchors.two (s : Anchors A) (o : A.Ordered) (e : A publicRow 2 x) :
    ∃ r i, rows A x = (ground,r) :: (secondRow,i) :: (rows A x).filter (overRow secondRow) := by
  have b := Table.trans s.second.bit e public_lt.le
  have a := Table.trans s.first.bit b first_lt.le
  obtain ⟨r,p⟩ := pays_at a
  obtain ⟨i,y⟩ := pays_at b
  refine ⟨r,i,?_⟩
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply (rows_asc A x).eq_of_mem_iff
  · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,(rows_asc _ _).filter _⟩⟩
    · intro u z
      rcases List.mem_cons.mp z with rfl|t
      · exact first_lt
      exact first_lt.trans (of_decide_eq_true (List.mem_filter.mp t).2)
    intro u z;exact of_decide_eq_true (List.mem_filter.mp z).2
  rintro ⟨h,k⟩
  rw [List.mem_cons,List.mem_cons,List.mem_filter,mem_rows,overRow,decide_eq_true_eq]
  constructor
  · intro t
    rcases lt_or_ge secondRow h with z|z
    · exact .inr (.inr ⟨t,z⟩)
    rcases s.low o t.1 z with rfl|rfl
    · exact .inl (Prod.ext rfl (le_antisymm (p.2 t.1) (t.2 p.1)))
    exact .inr (.inl (Prod.ext rfl (le_antisymm (y.2 t.1) (t.2 y.1))))
  rintro (u|u|⟨t,_⟩)
  · cases u;exact p
  · cases u;exact y
  exact t

theorem Anchors.remove (s : Anchors A) (o : A.Ordered) (e : A publicRow 2 x) :
    (rows A x).drop 2 = (rows A x).filter (overRow secondRow) := by
  obtain ⟨_,_,k⟩ := s.two o e
  exact congrArg (List.drop 2) k

theorem Anchors.actual (s : Anchors A) (o : A.Ordered) (e : A publicRow 2 x)
    (R : Receipts α) (p : LastPaid A x m H) :
    laterCharge R A x (secondRow < ·) = credit (account (posted R.toSheet A x) mark ((rows A x).drop 2))
      (ending R x m H) := by
  rw [s.remove o e,more_paid R p (public_lt.trans_le (p.high e))]

theorem Anchors.private (s : Anchors A) (o : A.Ordered) (e : A publicRow 2 x)
    (R : Receipts α) (h : Addr) : privateBill R A x secondRow h =
    account (posted R.toSheet A x) mark (((rows A x).drop 2).filter (through h)) := by
  rw [s.remove o e,List.filter_filter,privateBill]
  have eq : (fun a => through h a && overRow secondRow a) = rangeRows secondRow h := by
    funext a; simp [overRow,through,rangeRows,and_comm]
  rw [eq]
end
end R5Z.Fee
