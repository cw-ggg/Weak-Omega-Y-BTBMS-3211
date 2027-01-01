import R5ZFeePayStep
/-! 从真低接或连续转交后面的原生短返回和同档原私价，推出结余首件留存。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure
noncomputable section
variable {A : Table} {x i r m d n : ℕ} {H h g : Addr} {K : Type} [LinearOrder K] [OrderBot K]
  {R : Receipts K} {M : Sheet K} {C : Cash K} {a : Letter K} {b : Slot K} {D : List (Slot K)}

theorem Forward.route (w : Forward R A r H g a x) (p : LastPaid A r m H) (l : Band A H r g) :
    A (H.tip r 0) r x ∧ Ceiling A (m+1) x H := by
  cases w with
  | direct step cont =>
    subst x
    cases l with
    | top s => exact (end_not (top_end p s) cont).elim
    | mid s v u =>
      have t : 0 < H.deg := Nat.zero_lt_of_lt (group_tip p s.bit v u).2
      exact ⟨Table.lower s.bit (Loc.after (Table.root p.paid.1) ((Addr.permits_iff (Table.pos p.paid.1)).mpr t)) v,
        (ceiling_of_paid p.paid (Nat.lt_succ_self _)).next s v u⟩
  | low step =>
    obtain ⟨_,s⟩ := (link_iff.mp step).1
    exact ⟨s.atRoot.bit,s.ceiling p (Nat.lt_succ_self _)⟩

/-- 仅查紧后真转交、真实首低接两类原生短回。私价材料只在后者的同末次询问。 -/
structure ShortRows (R : Receipts K) (A : Table) : Prop where
  localStep : ∀ ⦃r m H g a d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    Forward R A r H g a (r+d) → A.Return r (r+d) → LastPaid A (r+d) m H → ¬ A.Over r d (r+1)
  privateStep : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Unfilled R r (R.name r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → LowerPacket R A r d H g

local notation "booked" => book A M C

theorem short_keeps (o : A.Ordered) (s : M.Siblings A) (v : Admissible A M C) (pos : ∀ i, ⊥ < M.packet i)
    (c : ShortRows booked A) (p : LastPaid A r m H) (t : 0 < H.deg)
    (ih : ∀ ⦃x i h⦄, r < x → LastPaid A x i h → 0 < h.deg → Desc ((booked).owed x i h)) :
    Keeps ((booked).atRow r H) (M.name r) H.deg m := by
  intro a b D l u e h y
  have all : ∀ x H, Reading booked A x H := fun x H => step_read v (compute _ _ _ x H)
  have z := (all _ _).valid p t s
  have f := credit_debit l.le z.1
  rw [e] at f
  obtain ⟨g,x,w,q,b0⟩ := read_forward p t (all r H) s h f.symm u y
  obtain ⟨low,cap⟩ := q.route p w
  have lx := Table.lt low
  have fee : laterCharge booked A x (H ≤ ·) = b::D := by
    rcases b0 with b0|b0
    · exact b0
    have desc : Desc (laterCharge booked A x (H ≤ ·)) := paid_desc
      (trace_exists (A.fits x) (H ≤ ·) x).choose_spec (fun ⦃_ _⦄ a y => a.trans y)
      (fun ⦃_ _⦄ p => ih lx p)
    exact (reduce_fixed desc).symm.trans b0
  have valid : (booked).ValidAt A x (H ≤ ·) := fun ⦃_ _⦄ a _ n => (all _ _).valid a n s
  rcases paid_return p low t cap s valid fee with l0|⟨ret,p',owed⟩
  · exact Prod.Lex.le_iff.mpr (.inl l0)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lx.le
  have lt : 0 < d := by omega
  have entry : Entry A r d (r+1) r m H := ⟨le_rfl,Nat.lt_succ_self _,Table.lt p.paid.1,
    ceiling_of_paid p'.paid (Table.lt p.paid.1),p,p'⟩
  have n := c.localStep p t w q ret p'
  have reg := (all _ _).register p' t s
  cases q with
  | direct _ _ val => rw [val];exact next_pure o ret lt n entry w reg owed pos
  | low k a0 a1 a2 val =>
    rw [val]
    exact next_part o ret lt n entry w reg owed pos a0 a1 a2 (c.privateStep p t w k a0 a1 a2 ret p')

theorem carried (o : A.Ordered) (s : M.Siblings A) (v : Admissible A M C) (pos : ∀ i, ⊥ < M.packet i)
    (c : ShortRows booked A) : Retained booked A := by
  have k : ∀ n x i H, A.n ≤ x+n → LastPaid A x i H → 0 < H.deg → Desc ((booked).owed x i H) := by
    intro n
    induction n with
    | zero => intro x i H u p;exact ((Table.bound p.paid.1).not_ge u).elim
    | succ n ih =>
      intro x i H u p t
      have keeps := short_keeps o s v pos c p t (fun ⦃_ _ _⦄ l => ih _ _ _ (by omega))
      apply keeps.due
      rw [compute,step]
      dsimp only
      split
      · simp only [close]
        split
        · exact paid_desc (trace_exists (A.fits (x+1)) _ _).choose_spec
            (fun ⦃_ _⦄ h l => h.trans_le l) (fun ⦃_ _⦄ => ih _ _ _ (by omega))
        split
        · exact .nil
        split <;> exact reduce_desc _
      exact .nil
  exact fun ⦃_ _ _⦄ p t => short_keeps o s v pos c p t (fun ⦃_ _ _⦄ _ => k A.n _ _ _ (by omega))
end
end R5Z.Fee
