import R5ZFeeRealTurn
/-! 饱和主点的真实续单不会改变普通父根给出的结余。无需对两单作对应假设。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α}
    {P : List (Letter α)} {D : List (Slot α)}

def emptyCash (α : Type) : Cash α := fun _ _ => ⟨[],[]⟩

theorem empty_ok (A : Table) (M : Sheet α) : Admissible A M (emptyCash α) :=
  fun ⦃_ _⦄ _ _ _ => .inl (by simp [emptyCash])

theorem Tender.sat_upper (s : SlotMax A (r+1) r g) (v : Tender R A r g P D)
    (l : LastPaid A (r+1) r g) (t : 0 < g.deg) (z : R.plus (r+1)) :
    reduce P ≤ reduce ((block A r (r+1)).map (chargedRow R.toSheet A (r+1))) := by
  cases v with
  | onward u => exact (end_not l u).elim
  | zero _ y => exact (t.ne' y).elim
  | bare _ _ y => exact (y z).elim
  | full _ _ _ cap =>
    rw [before_gross _ s t,reduce_split,saturated_issue s t z]
    exact (credit_strict _).monotone (stamp t cap).range.2.1

/-- 按紧后饱和列在旧行以下、同组、越组的三种真实地址结算。 -/
def satDegree (r : ℕ) (H g : Addr) :=
  if g < H.tip r 0 then 0 else if H < g then H.deg else g.deg

theorem sat_due (p : LastPaid A r m H) (n : 0 < H.deg) (e : Reading R A r H)
    (l : LastPaid A (r+1) r g) (t : 0 < g.deg) (z : R.plus (r+1)) :
    R.owed r m H = [mark m (pureFee (satDegree r H g))] := by
  rcases e.child with ⟨miss,h⟩|⟨y,P,s,v,b⟩
  · rw [Receipts.owed,satDegree,if_pos (miss l.paid.1)]
    exact Advance.due_low _ (by rw [h];exact nilLe _) _ _ _
  obtain rfl := le_antisymm (s.high l.paid.1) (l.high s.bit)
  rw [Receipts.owed,satDegree]
  split
  next a =>
    apply Advance.due_low
    rw [e.own,b]
    exact (v.sat_upper s l t z).trans (below_bound _ p.paid.1
      ⟨⟨_,s.bit⟩,fun ⦃_⦄ b => Nat.lt_succ_iff.mp b.left⟩ (fun ⦃_⦄ y => (s.high y).trans_lt a))
  next a =>
    split
    next high =>
      have u := (e.above p n high s.bit)
      rw [Advance.due,project,if_neg ((credit_pos _ _).trans u).not_ge,if_pos u]
    next high =>
      have f : Band A H r g := (le_of_not_gt high).eq_or_lt.elim
        (fun t => by subst g;exact .top s) (fun t => .mid s (le_of_not_gt a) t)
      have k : (R.atRow r H).valid (R.name r) H.deg := by
        rw [Advance.valid,e.own,b];exact v.shape p f n
      obtain ⟨lo,hi,tail⟩ := v.paid_full p f l t z
      apply Advance.saturated (R.pos _) t (f.le p) k
      · rw [b,e.own];exact lo
      · rw [b,e.own];exact hi
      rw [b,e.own];exact tail
end
end R5Z.Fee
