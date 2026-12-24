import R5WTapesJoint

/-! 同一验史程序。同一换名、裸首、改色与首切比较检查，保留附加检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5WJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WInternal R5WCode R5WHistory R5KProgram R5WDescent
noncomputable section
variable {n : ℕ} {D : Decoder n} {T : BitTest (good n)} {Q : Extra n}

abbrev checks (D : Decoder n) (Q : Extra n := R5WSiblings.unitCheck n) := R5WTapes.checks D Q

theorem available (n : ℕ) (Q : Extra n := R5WSiblings.unitCheck n) :
    ∃ (D : Decoder n) (T : BitTest (good n)), Certified D T ∧ D.Linear ∧ Verified D (checks D Q) := by
  obtain ⟨D,T,c,l⟩ := R5WInternal.available n
  obtain ⟨E,u,v,w,_⟩ := R5WTapes.joint c l Q
  exact ⟨E,T,u,v,w⟩

variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d t : Num V → Num V}

theorem same_history {P : Extra n} {j : Num V → Num V}
    (a : Book R H D Q d t) (b : Book R H D P d j) : t = j := by
  funext i
  exact le_antisymm (le_of_not_gt fun l => (a.least i).2 _ l (b.least i).1)
    (le_of_not_gt fun l => (b.least i).2 _ l (a.least i).1)

theorem checked {M : Thin.Model true (n+1) V} (names : BareRun.Named M.toHeadData)
    (w : Book R M.toHeadData D (checks D Q) d t)
    (ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) :
    R5WKeys.Checked R D ∧ R5WPrices.Sound R D ∧ (∀ i, R5WKeys.Profile R (d i)) := by
  obtain ⟨b,_,_,_,_,more⟩ := R5WLinkPrices.checked_layers R names w.finalCheck ad fall
  exact ⟨b,R5WPrices.sound D R names ad fall b (fun i => (more i).2.1),
    fun i => (more i).2.2.1⟩
end
end R5WJoin
