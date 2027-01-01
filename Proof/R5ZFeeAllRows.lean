import R5ZFeeLocal
/-! 保留末低实价的全列分解，末笔原价时可把收据合回完整名义账。 -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h b : Addr} {x q v m : ℕ}
    {M : Sheet α} {R : Receipts α}

theorem end_row (p : LastPaid A x m H) : rows A x = front A x H ++ [(H,m)] := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply (rows_asc A x).eq_of_mem_iff
  · exact List.pairwise_append.mpr ⟨(rows_asc A x).filter _,by simp,
      fun _ t _ u => by obtain rfl := List.mem_singleton.mp u;exact (at_front.mp t).2⟩
  intro a
  rw [mem_rows,List.mem_append,at_front,List.mem_singleton]
  constructor
  · intro y
    rcases (p.high y.1).lt_or_eq with t|t
    · exact .inl ⟨y,t⟩
    obtain ⟨i,h⟩ := a
    change i = H at t;subst i
    exact .inr (Prod.ext rfl (le_antisymm (p.paid.2 y.1) (y.2 p.paid.1)))
  exact fun z => z.elim And.left (fun i => by subst a;exact p.paid)

theorem sky_eq (M : Sheet α) (A : Table) (x : ℕ) :
    frontSlots M A x .sky = markedRows M A x (rows A x) := by
  have h : front A x .sky = rows A x := List.filter_eq_self.mpr
    (fun _ e => decide_eq_true (Addr.lt_sky (Table.pos (mem_rows.mp e).1)))
  rw [frontSlots,h];rfl

theorem sky_pay (M : Sheet α) (p : LastPaid A x m H) :
    ledger M A x .sky = credit (ledger M A x H) [mark m (chargedRow M A x H)] := by
  rw [ledger,sky_eq,end_row p,markedRows,List.map_append,List.map_singleton,reduce_split];rfl

theorem low_pay (R : Receipts α) (p : LastPaid A x m H) (z : H.deg = 0) :
    total R A x = credit (ledger R.toSheet A x H) [mark m (R.settleLow A x H)] := by
  have e : (front A x H).flatMap (tagged (posted R.toSheet A x)) = frontSlots R.toSheet A x H := by
    rw [frontSlots]
    suffices ∀ L : List Row, (∀ a ∈ L, a.1 < H) → L.flatMap (tagged (posted R.toSheet A x)) =
        markedRows R.toSheet A x L from this _ (fun _ v => (at_front.mp v).2)
    intro L
    induction L with
    | nil => intro;rfl
    | cons a L ih =>
      intro v
      have n : ¬ LastPaid A x a.2 a.1 := fun k => (v _ List.mem_cons_self).not_ge (k.high p.paid.1)
      rw [List.flatMap_cons,ih (fun _ h => v _ (List.mem_cons_of_mem _ h)),tagged,posted,if_neg n];rfl
  rw [total,paid_eq R p,ending,if_pos z,credit_nil,column,native,end_row p,List.flatMap_append,e,
    reduce_split,List.flatMap_cons,tagged,posted,if_pos p,if_pos z];rfl

theorem all_pay (R : Receipts α) (p : LastPaid A x m H) :
    total R A x = credit (ledger R.toSheet A x H) (R.final A x m H) := by
  rw [Receipts.final];split
  next t => exact low_pay R p t
  next t => exact total_eq R p (Nat.pos_of_ne_zero t)

theorem low_true (R : Receipts α) (p : LastPaid A x m H) (z : H.deg = 0) (w : m < q)
    (b : Inside A q x) (n : Inside A q (x+1)) : total R A x = ledger R.toSheet A x .sky := by
  have l := (Table.le p.paid.1).trans_lt w
  rw [sky_pay _ p,low_pay R p z,chargedRow,Sheet.nominal,if_pos z,
    Sheet.settle_live _ l b n,Sheet.old_eq _ l b]
end
end R5Z.Fee
