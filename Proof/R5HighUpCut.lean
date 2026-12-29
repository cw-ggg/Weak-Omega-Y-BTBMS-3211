import R5HighUpPoint

/-! 后切废记录可任取游标。首切以及每个实成员保留原游标。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 11000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5WDescent R5WChoose R5HighEvents Selection
open R5HighAux.Old (Code Tables Oracle Solves earlier)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {G : Grid K n B}

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} (f : Fees (B:=B) e)
    (T : Obj B → Oracle K (n+6) B)
namespace Fees
variable (cut : (f.book T).grid.E → Obj B → Num B.V)

def fibres (u : (f.book T).grid.E) : Fibre B.H (WithBot e.L) (O B.H) :=
  ⟨((f.book T).Y u).member,fun x => R5WFreeze.label e.R B.H x (cut u x),
    fun x => e.key.value x (cut u x),e.X.inputs.p.size⟩

structure Correct : Prop where
  first : ∀ x, cut (f.book T).grid.first x = (f.book T).physical.L.point (f.book T).grid.first x
  atMember : ∀ u x, ((f.book T).Y u).member x → cut u x = (f.book T).physical.L.point u x

variable {f T cut} (h : f.Correct T cut)
namespace Correct
include h

theorem raw : f.fibres T cut (f.book T).grid.first = e.X.raw e.key := by
  rw [← f.first T]
  unfold fibres
  simp only [h.first]
  rfl

theorem name {u : (f.book T).grid.E} {x : Obj B} (a : ((f.book T).Y u).member x) :
    (f.fibres T cut u).name x = ((f.book T).Y u).name x := by
  change R5WFreeze.label e.R B.H x (cut u x) = _
  rw [h.atMember u x a]; rfl

theorem key {u : (f.book T).grid.E} {x : Obj B} (a : ((f.book T).Y u).member x) :
    (f.fibres T cut u).key x = ((f.book T).Y u).key x := by
  change e.key.value x (cut u x) = _
  rw [h.atMember u x a]; rfl

theorem frozen (u : (f.book T).grid.E) (x : Obj B) (a : (f.fibres T cut u).member x) :
    (f.fibres T cut u).name x = ⊥ ∨
      ∃ j t, e.X.inputs.slots.atSlot x j t ∧ (f.fibres T cut u).name x = ↑t := by
  rw [h.name a]
  exact (f.book T).physical.frozen (f.book T).history e.X.names rfl u x a

end Correct
end Fees

end
end R5HighUp
