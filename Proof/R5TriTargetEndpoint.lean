import R5TriTargetLimit
import R5WEquality

/-! The two native strict cuts and the full weak-magma order. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift OmegaY.PTO R5WReselectReview

/-- This is the already proved direction, with the actual standard BTBMS order. -/
theorem upper3211 : R (fromLimit 0 [3,0,1,1,1]) ≤ rho3211 R5WEquality.wellOrder :=
  YNext.Omega.address_upper.trans_eq R5WEquality.equality

theorem address_path : IBLP.Path D (fromLimit 0 [3,0,1,1,1]) := by rw [address]; exact J_path

/-- Unconditional compatible initial embeddings. Both maps use the same rank. -/
theorem native_upper :
    ∃ (i : InitialSeg (priorTo (fromLimit 0 [3,0,1,1,1])) Before)
      (j : InitialSeg (priorTo (fromLimit 0 [3,0,1,1,1]))
        (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack)))),
      ∀ x, R5WEquality.iso (i x) = j x ∧
        OmegaY.PTO.rho (i x) = @Ordinal.typein _ _ (order_below address_path) x ∧
        @Ordinal.typein _ _ R5WEquality.wellOrder (j x) = OmegaY.PTO.rho (i x) := by
  letI := order_below address_path
  letI := R5WEquality.wellOrder
  obtain ⟨i⟩ := Ordinal.type_le_iff.mp
    ((strict_rank address_path).trans_le YNext.Omega.address_upper)
  exact ⟨i,i.trans R5WEquality.iso.toInitialSeg,fun x =>
    ⟨rfl,Ordinal.typein_apply i x,Ordinal.typein_apply R5WEquality.iso.toInitialSeg (i x)⟩⟩

theorem endpoint (u : ∀ K, 0 < K → Realized K) :
    omegaType = R (fromLimit 0 [3,0,1,1,1]) ∧
    R (fromLimit 0 [3,0,1,1,1]) = rho3211 R5WEquality.wellOrder :=
  ⟨exact_address u,(exact_address u).symm.trans R5WEquality.equality⟩

/-- The diagrams and ordinary matrices are both taken strictly below the named point. -/
def Native :=
    ∃ w : IsWellOrder {x : BTBMS.Std // BTBMS.Std.lt x (R4Validity.read WeakE.stack)}
        (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack))),
      @Ordinal.type _ _ (order_below address_path) = omegaType ∧
      omegaType = @Ordinal.type _ _ w ∧
      Nonempty (priorTo (fromLimit 0 [3,0,1,1,1]) ≃r Before) ∧
      Nonempty (priorTo (fromLimit 0 [3,0,1,1,1]) ≃r
        Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack)))

theorem native_of_closure (u : ∀ n : ℕ, ∃ K C, n < K ∧ Closure K C ∧ Root K 0 C) : Native := by
  letI := order_below address_path
  have e := (strict_rank address_path).trans ((congrArg R address).trans (by_closure u).symm)
  obtain ⟨f⟩ := Ordinal.type_eq.mp e
  exact ⟨R5WEquality.wellOrder,e,R5WEquality.equality,⟨f⟩,⟨f.trans R5WEquality.iso⟩⟩

theorem native (u : ∀ K, 0 < K → Realized K) : Native := by
  apply native_of_closure
  intro n
  obtain ⟨C,_,g,s⟩ := u (n+1) (Nat.zero_lt_succ _)
  exact ⟨n+1,C,Nat.lt_succ_self n,g.closure,s⟩

end R5TriTarget
