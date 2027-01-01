import R5ZRaiseNativeBT
import R5ZRaiseDescBT
/-! The native promotion always returns a readable word. Each recursive
    expansion of a non-stable ordinary head therefore ends at stable heads. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries.ClimbBT
open BTBMS (Forest)
open R5ZZoneBTRun (RealHead)
open R5ZRaiseDescBT (Stable Readable Finishes children rank)
open R5ZTreeBT (book depth)
open R5ZRaisedBT (Installed encode word decode)

theorem readable : Readable := by
  intro d u _ y e
  obtain ⟨z,t,_,_,_,_,v,k,_⟩ := R5ZRaiseNativeBT.run u
  obtain rfl := Option.some.inj (e.symm.trans t)
  exact ⟨v.1,k⟩

theorem finishes {d : Forest} (u : RealHead d) : Finishes d :=
  R5ZRaiseDescBT.terminates readable u

theorem step {d : Forest} (u : RealHead d) (f : ¬ Stable d) :
    ∃ w, word d = some w ∧ encode d = some w ∧ Installed (book d) d w ∧
      decode (R5ZTreeBT.depth d) (book d) w = some d ∧
      ∀ h ∈ children d w, RealHead h ∧ rank h < rank d ∧ Finishes h := by
  obtain ⟨y,_,_,_,p,e,t,_,k⟩ := R5ZRaiseNativeBT.run u
  refine ⟨_,p,e,t,k,?_⟩
  intro h m
  obtain ⟨a,b⟩ := R5ZRaiseDescBT.encoded e f (R5ZRaiseDescBT.mem_children.mp m)
  exact ⟨a,b,finishes a⟩
end R5Z.Cantor.Queries.ClimbBT
