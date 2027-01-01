import R5ZFeeAssemble
/-! §7.3 同一末高同一付款父的后件只能来自原生真实返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure
noncomputable section
variable {A : Table} {x i r m q d : ℕ} {H h g : Addr} {X : List ℕ}

theorem returns_at (p : LastPaid A r m H) (u : A (H.tip r 0) r x) (t : A H m x) :
    A.Return r x := by
  have low : ∀ ⦃a k⦄, A k a r → A k a x := by
    intro a k b
    rcases (p.high b).lt_or_eq with z|eq
    · exact (Table.branch u (Table.lt b) (Addr.lt_tip (Table.valid b)
        ((Table.size b).trans (Table.lt b)) z 0).le).mpr b
    subst k
    rcases (p.paid.2 b).lt_or_eq with y|rfl
    · exact (Table.branch t y le_rfl).mpr ((Table.branch p.paid.1 y le_rfl).mp b)
    exact t
  intro h i v
  refine ⟨fun b => low b,fun b => ?_⟩
  by_contra n
  obtain ⟨_,_,_,_,y,e⟩ := Table.order u v b n
  exact e (low y)

theorem same_high (p : LastPaid A r m H) (u : A (H.tip r 0) r x)
    (c : Ceiling A (m+1) x H) (v : A h m x) (w : H ≤ h) :
    A.Return r x ∧ LastPaid A x m H := by
  have t := Table.lower v (Table.loc p.paid.1) w
  have y := returns_at p u t
  refine ⟨y,⟨t,fun ⦃_⦄ b => le_of_not_gt fun l => (lt_irrefl _) (c l b)⟩,?_⟩
  intro a k b
  rcases lt_or_ge a r with z|z
  · exact p.high ((y z).mpr b)
  exact (c ((Table.lt p.paid.1).trans_le z) b).le

theorem single_trace (p : LastPaid A x m H) (v : Trace (col A x) x (H ≤ ·) (m::X)) : X = [] := by
  cases v with
  | cons a v =>
    cases v with
    | nil => rfl
    | cons b _ => exact (b.allow.2.not_ge ((p.high b.bit).trans a.allow)).elim

variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α}
  {a : Slot α} {D : List (Slot α)}

theorem paid_return (p : LastPaid A r m H) (u : A (H.tip r 0) r x) (s : 0 < H.deg)
    (c : Ceiling A (m+1) x H) (b : R.Siblings A) (z : R.ValidAt A x (H ≤ ·))
    (e : laterCharge R A x (H ≤ ·) = a::D) :
    (ofLex a).1 < m ∨ A.Return r x ∧ LastPaid A x m H ∧ R.owed x m H = a::D := by
  obtain ⟨X,v⟩ := trace_exists (A.fits x) (H ≤ ·) x
  rw [later_charge _ v] at e
  cases X with
  | nil => contradiction
  | cons j X =>
    have l := Table.lt p.paid.1
    have w : ∀ i ∈ j::X, i < r := fun i y => (trace_limit v (q:=m+1)
      (fun ⦃_ _⦄ h b => c.high b h) _ y).trans_le l
    obtain ⟨k,T,h⟩ := Receipts.starts b z (.inr ⟨_,u⟩) v w
      (fun ⦃_ _⦄ l t => l.trans t)
    have eq : (ofLex a).1 = j := congrArg (fun u => (ofLex u).1) (List.cons.inj (e.symm.trans h)).1
    have first : ∃ y, A y j x ∧ H ≤ y := by cases v with | cons a _ => exact ⟨_,a.bit,a.allow⟩
    obtain ⟨y,t,y'⟩ := first
    rcases (Nat.lt_succ_iff.mp (c.high t y')).lt_or_eq with l|rfl
    · exact .inl (eq.trans_lt l)
    obtain ⟨w',p'⟩ := same_high p u c t y'
    obtain rfl := single_trace p' v
    obtain ⟨g,k,_,q⟩ := trace_last v (fun ⦃_ _⦄ l t => l.trans t)
    obtain rfl := (p'.unique q).2
    rw [Receipts.paid_last _ k,Receipts.final,if_neg s.ne'] at e
    exact .inr ⟨w',p',e⟩
end
end R5Z.Fee
