import R5ZFeeTrialBook
/-! 私段后的真实第一低接。紧后主点与低接在原付款父上的逐行对照。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {M : Sheet α}

theorem LowLink.paying (u : LowLink A r x H ground) (t : ground < h) (y : A h r x) :
    Pays (col A x) h r := by
  refine ⟨y,fun ⦃i⦄ b => ?_⟩
  rcases (u.direct.2 ⟨_,b⟩).lt_or_eq with l|l
  · exact Nat.lt_succ_iff.mp l
  subst i;exact (t.not_ge (u.lowest.high b)).elim

theorem LowLink.front (u : LowLink A r x H ground) (a : A (H.tip r 0) r (r+1))
    (t : ground < h) (b : h ≤ H.tip r 0) : Pays (col A x) h r ↔ A h h.q (r+1) := by
  rw [at_child a b]
  exact ⟨fun e => Table.lower a (Table.loc e.1) b,
    fun e => u.paying t (Table.lower u.atRoot.bit (Table.loc e) b)⟩

def lowerRows (A : Table) (r : ℕ) (H : Addr) (keep : Addr → Bool) :=
  (((front A (r+1) (H.tip r 0)).map Prod.fst).filter keep)

theorem LowLink.block_eq (u : LowLink A r x H ground) (a : A (H.tip r 0) r (r+1))
    (t : ground < H.tip r 0) (keep : Addr → Bool) (z : keep ground = false) (k : keep (H.tip r 0) = true) :
    (block A r x).filter keep = lowerRows A r H keep ++ [H.tip r 0] := by
  apply ((block_sorted A r x).filter keep).eq_of_mem_iff
  · apply List.pairwise_append.mpr
    refine ⟨(front_sorted _ _ _).filter _,by simp,?_⟩
    intro i y j e
    obtain rfl := List.mem_singleton.mp e
    exact (row_bit.mp (List.mem_filter.mp y).1).2
  intro h
  rw [List.mem_filter,block_mem,List.mem_append,lowerRows,List.mem_filter,row_bit,List.mem_singleton]
  constructor
  · rintro ⟨b,m⟩
    have e := u.atRoot.high b.1
    have w : ground < h := (ground_le (Table.valid b.1)).lt_of_ne (by rintro rfl;simp [z] at m)
    exact e.lt_or_eq.imp_left fun l => ⟨⟨(u.front a w e).mp b,l⟩,m⟩
  rintro (⟨⟨v,b⟩,m⟩|rfl)
  · have w : ground < h := (ground_le (Table.valid v)).lt_of_ne (by rintro rfl;simp [z] at m)
    exact ⟨(u.front a w b.le).mpr v,m⟩
  exact ⟨u.paying t u.atRoot.bit,k⟩

theorem LowLink.earlier_rows (u : LowLink A r x H ground) (p : LastPaid A r m H)
    (t : 0 < H.deg) (y : A h v x) : H.tip r 0 < h ↔ H ≤ h := by
  refine ⟨fun a => le_of_not_gt fun b => ?_,fun b => (Addr.tip_lt H r 0).trans_le b⟩
  rcases (u.direct.2 ⟨_,y⟩).lt_or_eq with l|l
  · rcases (Nat.lt_succ_iff.mp l).lt_or_eq with e|rfl
    · exact a.not_ge (Addr.lt_tip (Table.valid y) ((Table.size y).trans e) b 0).le
    exact a.not_ge (u.atRoot.high y)
  subst v;exact a.not_ge ((u.lowest.high y).trans (ground_gap p.paid.1 t).le)

theorem LowLink.over_fee (u : LowLink A r x H ground) (p : LastPaid A r m H)
    (t : 0 < H.deg) (R : Receipts α) :
    laterCharge R A x (H.tip r 0 < ·) = laterCharge R A x (H ≤ ·) := by
  obtain ⟨X,v⟩ := trace_exists (A.fits x) (H.tip r 0 < ·) x
  obtain ⟨w,e⟩ := same_sieve R v (ok':=(H ≤ ·)) (fun ⦃_ _⦄ y => u.earlier_rows p t y)
  rw [later_charge R v,later_charge R w,e]
end
end R5Z.Fee
