import R5ZFeeNamed
/-! 沿真实转交递推，保留同父段和换父后的全部名次。不要求原给定树在表上已有查名结果。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}
    {X : List ℕ} {ok : Addr → Prop} {D : List (Slot α)} {a : Letter α}
local notation "booked" => book A M C

theorem from_later (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 r)
    (p : LastPaid A r m H) (t : 0 < H.deg) (v : Band A H r g)
    (w : Forward booked A r H g a x)
    (ih : ∀ ⦃x i h⦄, r < x → A publicRow 2 x → LastPaid A x i h → 0 < h.deg →
      Named A x (i+1) ((booked).owed x i h)) : Named A r (m+1) (laterCharge booked A x (H ≤ ·)) := by
  obtain ⟨y,k⟩ := w.route p v
  have u := s.gap o p.paid.1 t
  have u' := s.enter o z y u
  have h := (s.positive o p.paid.1 t).1
  exact (paid_named s o u' (trace_exists (A.fits x) (H ≤ ·) x).choose_spec
    (fun ⦃_ _⦄ a b => a.trans b) (fun ⦃_⦄ a => h.trans_le a)
    (fun ⦃_ _⦄ a b => k.high b a) (fun ⦃_ _⦄ => ih (Table.lt y) u')).previous y u.le (Table.lt p.paid.1)

theorem owed_named (s : Anchors A) (o : A.Ordered) (siblings : M.Siblings A) (cap : Admissible A M C)
    (z : A publicRow 2 r) (p : LastPaid A r m H) (t : 0 < H.deg) :
    Named A r (m+1) ((booked).owed r m H) := by
  suffices ∀ n, A.n ≤ r+n → Named A r (m+1) ((booked).owed r m H) from this A.n (by omega)
  intro n
  induction n generalizing r m H with
  | zero => intro l;exact ((Table.bound p.paid.1).not_ge l).elim
  | succ n ih =>
    intro l
    have here := (s.supplied o z p.paid.1 (s.positive o p.paid.1 t).1).2
    have one (a : Letter α) := Named.one (Nat.lt_succ_self m) here a
    rw [Receipts.owed,Advance.due,project]
    split
    · exact one _
    next lo =>
      split
      · exact one _
      next hi =>
        cases e : debit ((booked).atRow r H).prior ((booked).atRow r H).incoming with
        | nil => intro _ y;contradiction
        | cons a X =>
          rw [Projection.middle]
          split
          next test =>
            obtain ⟨rfl,small⟩ := test
            have read := step_read cap (compute A M C r H)
            have bound := credit_debit (lt_of_not_ge lo).le (read.valid p t siblings).1
            rw [e] at bound
            have rest : Named A r (m+1) ((booked).atRow r H).later := by
              cases y : ((booked).atRow r H).later with
              | nil => intro _ b;contradiction
              | cons b D =>
                obtain ⟨g,x,v,w,c⟩ := read_forward p t read siblings small bound.symm (le_of_not_gt hi) y
                have u := from_later s o z p t v w (fun ⦃_ _ _⦄ h u k f => ih u k f (by omega))
                exact c.elim (fun h => h ▸ u) (fun h => h ▸ u.reduced)
            intro u y
            rcases List.mem_cons.mp y with rfl|b
            · exact ⟨Nat.lt_succ_self _,here⟩
            exact rest.cut _ _ b
          exact one _

theorem later_named (s : Anchors A) (o : A.Ordered) (siblings : M.Siblings A) (cap : Admissible A M C)
    (z : A publicRow 2 x) (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) (f : ∀ ⦃a⦄, ok a → secondRow < a)
    (bound : ∀ ⦃i h⦄, ok h → A h i x → i < q) :
    Named A x q (laterCharge booked A x ok) :=
  paid_named s o z (trace_exists (A.fits x) ok x).choose_spec u f bound (fun ⦃_ _⦄ => owed_named s o siblings cap z)
end
end R5Z.Fee
