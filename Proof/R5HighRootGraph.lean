import R5HighRootSeed

/-! 直接读取共同参数中的严格终词降列。所有核验和选池共用原解码器及同一本历史。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9000
namespace R5HighRoot
open R5WInternal R5WCode OneY.PairPTO.ACA Second R5WDescent Function
open OmegaY.PTO.Gap Thin Reduct R5KProgram R4Forest HeadClock R5WHistory R5HighUp
open _root_.OmegaY.PTO.Gap.Thin.Canonical HeadClock.OldDef
noncomputable section
variable {B : Base} {k n : ℕ} {z : Obj B}

abbrev audit (k : ℕ) := R5WJoin.checks (decoderFor k)
  (R5WCrossJoin.query (decoderFor k) (R5WEqualityAudit.checks k))

theorem graph (r : Ready B) (c : Checks B k n) (path : oldGraph B k n z) :
    letI := numOrder B.H
    ∃ (_ : Zero (Num B.V)) (R : RawModel (Tests B.V)) (d t : Num B.V → Num B.V),
      (∀ i y, Descent.At (Tests B.V) (Reduct.read B.V z.val) i y ↔ d i = y) ∧
      (∀ i, terminal k n (Tests B.V) (d i)) ∧
      Book R B.H (decoderFor k) (audit k) d t ∧ Tables R k t ∧
      R5WKeys.Checked R (decoderFor k) ∧ R5WPrices.Sound R (decoderFor k) ∧
      (∀ i, R5WKeys.Profile R (d i)) ∧ Nonempty (Request R B.H (decoderFor k) d R.toRaw) := by
  letI := numOrder B.H
  obtain ⟨o,R,h,mix⟩ := R5WModelReview.shared r.names
  obtain ⟨d,ad,read,term,marks,lt,t,b⟩ := R5HighBack.book r.names path (R5HighBack.checkedVertex r c) R
  obtain ⟨cert,_,_,_⟩ := R5WReselectReview.extended (R5WEqualityAudit.checks k)
  obtain ⟨check,_,_,_,_,more⟩ := R5WLinkPrices.checked_layers R r.names b.finalCheck ad lt
  exact ⟨o,R,d,t,read,term,b,tables R r.names b,check,
    R5WPrices.sound (decoderFor k) R r.names ad lt check (fun i => (more i).2.1),
    fun i => (more i).2.2.1,request R r.names r.vl cert b ad marks lt h mix⟩

end
end R5HighRoot
