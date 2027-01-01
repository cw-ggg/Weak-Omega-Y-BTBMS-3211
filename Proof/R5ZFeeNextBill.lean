import R5ZFeeAgain
/-! 同父返回在下一末高入账的第一笔。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x i r m d : ℕ} {H h g : Addr}
  {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {a : Slot α} {D : List (Slot α)}

theorem fixed_read (v : R.Register A x H) (m : ℕ) : R.read x m H (R.name x) = R.owed x m H :=
  Advance.fixed (R.pos _) v.valid m

theorem early_band (p : Entry A r d (r+1) r m H) (b : Band A H r g)
    (k : SlotMax A (r+d+1) (r+d) h) (u : H.tip (r+d) 0 ≤ h) (l : h ≤ g.map (push r d)) :
    Band A H (r+d) h ∧ (h = g.map (push r d) ∨ h.deg < g.deg) := by
  have e := early_map (d:=d) p.left.paid.1 p.old
  have f : h ≤ H := by
    cases b with
    | top => rwa [e] at l
    | mid _ _ t => exact l.trans ((Addr.strict (pushMono r d) t).le.trans_eq e)
  constructor
  · rcases f.lt_or_eq with t|rfl
    · exact .mid k u t
    exact .top k
  rcases l.eq_or_lt with l|l
  · exact .inl l
  right
  cases b with
  | top => rw [e] at l;exact (group_tip p.right k.bit u l).2
  | mid s y v =>
    have j := (group_tip p.left s.bit y v).1
    have t := (Addr.strict (pushMono r d) v).trans_eq e
    have w := (group_tip p.right k.bit u (l.trans t)).1
    conv at l => lhs;rw [w]
    conv at l => rhs;rw [j,Addr.map_tip,e,push_at]
    exact lt_of_not_ge fun z => z.eq_or_lt.elim (fun z => l.ne (by rw [z]))
      (fun z => l.asymm (Addr.tip_right _ _ z))

theorem probe (o : A.Ordered) (v : A.Return r (r+d)) (u : 0 < d)
    (n : ¬ A.Over r d (r+1)) (p : Entry A r d (r+1) r m H) (b : Band A H r g)
    (k : R.Register A (r+d) H) (e : R.owed (r+d) m H = a::D) (pos : ∀ i, ⊥ < R.packet i) :
    a ≤ mark m (pureFee 0) ∨ ∃ h, Band A H (r+d) h ∧ a ≤ mark m (pureFee h.deg) ∧
      (h.deg < g.deg ∨ h = g.map (push r d) ∧ (LastPaid A (r+1) r g →
        LastPaid A (r+d+1) (r+d) h ∧ records A (r+d+1) = (records A (r+1)).map (moved r d))) := by
  rw [← fixed_read k] at e
  by_cases t : Miss A (r+d) H
  · rw [k.low_read t _ (R.pos _)] at e;exact .inl (List.cons.inj e).1.ge
  obtain ⟨h,s,w⟩ : ∃ h, SlotMax A (r+d+1) (r+d) h ∧ H.tip (r+d) 0 ≤ h := by
    unfold Miss at t
    push Not at t
    obtain ⟨g,x,l⟩ := t
    obtain ⟨h,s⟩ := slotMax (show A.BelowCol (r+d) (r+d+1) from ⟨_,x⟩)
    exact ⟨h,s,l.trans (s.high x)⟩
  obtain ⟨l,y⟩ := first_head o v u n b.max s
  obtain ⟨z,t⟩ := early_band p b s w l
  obtain ⟨c,T,hc,b',_⟩ := k.tier p.right z pos (R.pos _) le_rfl
  exact .inr ⟨_,z,((List.cons.inj (e.symm.trans hc)).1.le.trans ((mark_strict _).monotone b')),
    t.symm.imp_right (fun t => ⟨t,y t⟩)⟩

theorem next_pure (o : A.Ordered) (v : A.Return r (r+d)) (u : 0 < d)
    (n : ¬ A.Over r d (r+1)) (p : Entry A r d (r+1) r m H) (b : Band A H r g)
    (k : R.Register A (r+d) H) (e : R.owed (r+d) m H = a::D) (pos : ∀ i, ⊥ < R.packet i) :
    a ≤ mark m (pureFee g.deg) := by
  rcases probe o v u n p b k e pos with y|⟨h,_,y,t⟩
  · exact y.trans ((mark_strict _).monotone (pure_le (Nat.zero_le _)))
  refine y.trans ((mark_strict _).monotone (pure_le ?_))
  exact t.elim le_of_lt (fun z => by rw [z.1,Addr.deg_map])

/-- 只在同一末价确实未满且新位同次结束时识别这一份私片。 -/
def LowerPacket (R : Receipts α) (A : Table) (r d : ℕ) (H g : Addr) :=
  LastPaid A (r+d+1) (r+d) (g.map (push r d)) → Band A H (r+d) (g.map (push r d)) →
    records A (r+d+1) = (records A (r+1)).map (moved r d) →
    ¬ R.plus (r+d+1) ∧ R.packet (r+d+1) ≤ R.packet (r+1)

theorem next_part (o : A.Ordered) (v : A.Return r (r+d)) (u : 0 < d)
    (n : ¬ A.Over r d (r+1)) (p : Entry A r d (r+1) r m H) (b : Band A H r g)
    (k : R.Register A (r+d) H) (e : R.owed (r+d) m H = a::D) (pos : ∀ i, ⊥ < R.packet i)
    (s : LastPaid A (r+1) r g) (t : 0 < g.deg) (y : Unfilled R r (R.name r))
    (z : LowerPacket R A r d H g) :
    a ≤ mark m (lowFee (g.deg-1) (R.packet (r+1))) := by
  have early : ∀ i, i < g.deg → pureFee i ≤ lowFee (g.deg-1) (R.packet (r+1)) :=
    fun i a => (pure_le (α:=α) (show i ≤ g.deg-1 by omega)).trans (Prod.Lex.le_iff.mpr (.inr ⟨rfl,show (⊥ : α) ≤ R.packet (r+1) from bot_le⟩))
  rcases probe o v u n p b k e pos with h|⟨h,j,f,l|⟨rfl,moved⟩⟩
  · exact h.trans ((mark_strict _).monotone (early _ t))
  · exact f.trans ((mark_strict _).monotone (early _ l))
  obtain ⟨h,row⟩ := moved s
  obtain ⟨h0,a0⟩ := z h j row
  have low : Unfilled R (r+d) (R.name (r+d)) :=
    ⟨h0,(a0.trans_lt y.2).trans_le (R.mono.monotone (Nat.le_add_right _ _))⟩
  have d0 := k.opened p.right j h (R.pos _) le_rfl (by rw [Addr.deg_map];exact t) low
  rw [fixed_read k,e,Addr.deg_map] at d0
  exact (List.cons.inj d0).1.le.trans ((mark_strict _).monotone (Prod.Lex.le_iff.mpr (.inr ⟨rfl,a0⟩)))
end
end R5Z.Fee
