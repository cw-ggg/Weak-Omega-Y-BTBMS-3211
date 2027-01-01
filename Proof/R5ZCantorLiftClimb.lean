import R5ZCantorLiftNative
import R5ZStableY
import R5ZRaisedInsideY
import R5ZRaiseTagsY
import R5ZRaiseTagsBT
/-! All actual recursive promotion calls are smaller and preserve finite labels.
    No obligation concerning the internal calls of a stable resolver is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
open R5ZRaisedY (promote stage book)
open R5ZRaisedInsideY (internal)
open Heads (Forward)

theorem charged : R5ZStableY.Remaining := fun _ _ _ _ _ a _ _ => internal a

theorem finishesY {x : Word} (v : R5ZZoneYRun.RealHead x) : R5ZStableY.Finishes x :=
  R5ZStableY.terminates_of_internal charged v

theorem weak_declines : yRun.Declines R5ZZoneYRun.RealHead where
  raise x v a := by
    obtain ⟨ds,_,e,_⟩ := R5ZStableY.readable charged _ v a
    exact ⟨_,_,e⟩
  drop x v a b w e h k := by
    obtain ⟨ds,_,p,g⟩ := R5ZStableY.readable charged _ v a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans p))
    exact R5ZStableY.descend v a p g k

theorem toB_eq (r : Forward) {x : Word} (v : R5ZZoneYRun.RealHead x) :
    toB r x = yRun.step bRun r (toB r) x := weak_declines.equation bRun r v

theorem weak_finite : yRun.Declines yFace.Fin where
  raise x v := weak_declines.raise x v.1
  drop x v a b w e h k := by
    refine ⟨?_,(weak_declines.drop x v.1 a b w e h k).2⟩
    obtain ⟨_,_,_,_,u⟩ := stage v.1
    obtain ⟨ds,p,_,high,_,blocks⟩ := R5ZRaiseTagsY.promote_finite v u (internal u)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans p))
    rcases k with m|⟨d,m,k⟩
    · exact (high _ m).1
    exact (blocks _ m).2.1 _ k

theorem ordinary_finite : bRun.Declines bFace.Fin where
  raise x v := ordinary.raise x v.1
  drop x v a b w e h k := by
    refine ⟨?_,(ordinary.drop x v.1 a b w e h k).2⟩
    obtain ⟨y,_,_,_,t,i,_⟩ := R5ZRaiseNativeBT.run v.1
    change upB x = some (b,w) at e
    rw [upB,t,Option.map_some] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact R5ZRaiseTagsBT.encoded v i k

theorem lowerY {x : Word} {b : Named.Books Word Word} {w : List Word}
    (v : R5ZZoneYRun.RealHead x) (e : yRun.raise x = some (b,w)) : yRun.lower b w = some x := by
  obtain ⟨_,_,_,_,u⟩ := stage v
  obtain ⟨_,_,p,_,l,_⟩ := R5ZRaisedInsideY.result u
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans p))
  exact l

theorem lowerBT {x : Forest} {b : BBook} {w : List Forest}
    (v : R5ZZoneBTRun.RealHead x) (e : bRun.raise x = some (b,w)) : bRun.lower b w = some x := by
  obtain ⟨_,_,_,_,t,_⟩ := R5ZRaiseNativeBT.run v
  change upB x = some (b,w) at e
  rw [upB,t,Option.map_some] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact lowerB v t
end R5Z.Cantor.Queries.LiftRun
