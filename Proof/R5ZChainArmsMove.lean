import R5ZChainArmsCompare

/-! 内行以外的运输条件自动成立。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open WeakE.Cover (Letter)
open R5ZChain.HZY.Cap (label)
variable {h g : Addr} {r t i j a x k : ℕ} {v w : Digits}

def NeedLE (h : Addr) (v w : Digits) := ∀ r t, h = branchAt r t → v.val ≤ w.val

theorem stays_price (m : Kind h) (d : NeedLE h v w) : charge h v ≤ charge h w := by
  rcases m with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨r,t,_,_,rfl⟩
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  rcases (d r t rfl).eq_or_lt with e|e
  · change label _ :: v.val ≤ label _ :: w.val;rw [e]
  exact (List.cons_lt_cons_self.mpr e).le

theorem mark_move (l : 4 ≤ a) (x k r : ℕ) :
    label (mv x a k r-2) = LetterHeight.move (a-2) (k*(x-2-(a-2))) (label (r-2)) := by
  have e : mv x a k r-2 = WeakE.Cover.slide (x-2) (a-2) k (r-2) := by
    rcases lt_or_ge r 4 with y|y
    · rw [show mv x a k r = r from push_left (y.trans_le l)]
      exact (if_pos (by omega : r-2 < a-2)).symm
    exact adjust l y _ _
  rw [e];rfl

theorem charge_move (m : Kind h) (l : 4 ≤ a) (x k : ℕ) (w : Digits) :
    charge (h.map (mv x a k)) w = shifted x a k (charge h w) := by
  have single (r : ℕ) : charge ((bare r 0).map (mv x a k)) w = shifted x a k (charge (bare r 0) w) := by
    change [label (mv x a k r-2)] = _;rw [mark_move l];rfl
  rcases m with rfl|⟨r,_,rfl⟩|⟨r,_,rfl⟩|⟨r,t,_,_,rfl⟩
  · exact single _
  · exact single _
  · change high (mv x a k r-2) = _;unfold high;rw [mark_move l];rfl
  change label (mv x a k r-2) :: w.val = shifted x a k (label (r-2) :: w.val)
  rw [mark_move l];exact congrArg (List.cons _) (w.small.fixed (by omega : 1 < a-2)
    (x:=x-2) (k:=k)).symm

theorem cheaper_move (m : Kind h) (l : 4 ≤ a) (d : NeedLE h v w) :
    charge (h.map (mv x a k)) v ≤ shifted x a k (charge h w) := by
  rcases m with rfl|⟨r,u,rfl⟩|⟨r,u,rfl⟩|⟨r,t,u,y,rfl⟩
  · exact (charge_move (.inl rfl) l x k w).le
  · exact (charge_move (.inr (.inl ⟨_,u,rfl⟩)) l x k w).le
  · exact (charge_move (.inr (.inr (.inl ⟨_,u,rfl⟩))) l x k w).le
  have z : 4 ≤ mv x a k r := by unfold mv OneY.Normalization.push;split <;> omega
  have b := OneY.Normalization.push_strict a (k*(x-a)) y
  apply le_trans _ (charge_move (.inr (.inr (.inr ⟨r,t,u,y,rfl⟩))) l x k w).le
  apply stays_price (.inr (.inr (.inr ⟨_,_,z,b,rfl⟩)))
  exact fun _ _ _ => d r t rfl
end R5ZChainArms
