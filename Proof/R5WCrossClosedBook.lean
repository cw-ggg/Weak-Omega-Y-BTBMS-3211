import R5WCrossClosedAudit
import R5WKeysJoint

/-! 与跨层重选使用相同的程序和验史。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WCrossClosed
open OneY.PairPTO.ACA Second R5WInternal R5WCode R5WPool R5WBranches R5WCrossStep
open R5WHistory (Extra Book Verified)
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent Function R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}

abbrev checks (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  R5WKeys.checks D ((extra D).and Q)

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WKeys.joint c l ((extra D).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,n,α,β,γ,δ,ε,ζ,η⟩ := h j g
  exact ⟨r,s,q,p,d,f,n,α,β,γ,δ,ε,(extra_congr B D b _).mpr ζ,η⟩

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d h : Num V → Num V} {z w : Num V}

def Strict (R : RawModel (Tests V)) (D : Decoder m) (d : Num V → Num V) :=
  ∀ ⦃z w⦄, InPool R d z → InPool R d w → Below R z w → CleanLT R D (loc R w) (loc R z)

/-- 用后面的任一充分大读数检验两地址及母所在历史，不假设步迹码小于源字。 -/
theorem strict (names : BareRun.Named H) (s : Source R D d) (b : Book R H D Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ i, Check R D (d i)) : Strict R D d := by
  intro z w p q down
  have a := s.atRoot R p
  have c := s.atRoot R q
  obtain ⟨i,e,_⟩ := p
  obtain ⟨n,l⟩ := R5WMixedRows.unbounded R names ad fall (max (h i) (max z w))
  rw [max_le_iff,max_le_iff] at l
  have f : R5WMixedRows.terminal R m (h i) = d i := (b.finish i).2
  have pos : R.zero < R.left z := ((R5WBlocks.zero_le R _).trans_lt a.closed.1).trans_le
    (((s.marked i).2.1.1 _ (a.bound.trans_eq e)).1.trans a.bound)
  have eq := e.trans f.symm
  exact ok n _ ((R5WBlocks.lt_next R).mpr l.1) (pos.trans_eq eq).ne'
    z ((R5WBlocks.lt_next R).mpr l.2.1) eq a.closed w ((R5WBlocks.lt_next R).mpr l.2.2) down c.closed

theorem checked (names : BareRun.Named H) (s : Source R D d) (b : Book R H D (checks D Q) d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i)) :
    Strict R D d ∧ ∀ i, Q.check R (d i) := by
  have both (i) : Check R D (d i) ∧ Q.check R (d i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,t⟩ := b.finalCheck i
    exact ⟨a,t⟩
  exact ⟨strict names s b ad fall (fun i => (both i).1),fun i => (both i).2⟩
end
end R5WCrossClosed
