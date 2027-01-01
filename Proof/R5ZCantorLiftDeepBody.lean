import R5ZCantorLiftDeepWrite
/-! Compression of an arbitrary ordinary weak body with no holes. The native
head is recovered without placing any temporary labels. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 17000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZTipCompress
open R5ZZoneYRun (values names atHead render install install_ordinary fullHead replace refill_same)
open R5ZStableScanY (yCodec two)
open Weak (Word)

theorem bare_body (g : R5ZZoneYRun.Zones) (h : values g = []) :
    R5ZZoneYRun.body g = (render g).map Int.ofNat := by
  induction g with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | keep x => exact congrArg (List.cons (Int.ofNat x)) (ih h)
    | hole m ds w => contradiction

theorem clean {w : Word} (p : R5ZYZone.Internal w) (z : names w = []) :
    YSide.frame.body w = YSide.encode ((fullHead w).map Int.ofNat) ∧ replace w [] = w := by
  have e : render (atHead false w) = fullHead w := install_ordinary p
  constructor
  · exact congrArg YSide.encode ((bare_body _ z).trans (congrArg (List.map Int.ofNat) e))
  change R5ZZoneYRun.dropBase (render (R5ZZoneYRun.refill (atHead false w) [])) = w
  rw [←z, names,refill_same,e];rfl

theorem compressed (k m : ℕ) :
    yCodec.compressTip m two (body k) [] = some (Even.letter k,[]) ∧
    yCodec.expandTip m two (Even.letter k) [] = some (body k,[]) := by
  have a : R5ZYZone.Internal (Even.letter k) := (Even.all k).native.fin.1.1
  have b : names (Even.letter k) = [] := R5ZEvenFamily.no_names k
  have c : YSide.frame.body (Even.letter k) = body k := (clean a b).1
  rw [←c]
  constructor
  · change (YSide.frame.install (YSide.frame.body (Even.letter k)) []).bind (fun h => some (h,[])) = _
    rw [YSide.install_body a [] (congrArg List.length b),(clean a b).2];rfl
  change (Named.demote Codec.words (book Codec.words m ([] : List ℕ)) (names (Even.letter k))).bind
    (fun ts => (ts.mapM (rebuildAt (fetch R5ZTipStruct.Tip.k []) 2)).bind
      (fun w => some (YSide.frame.body (Even.letter k),w))) = _
  rw [b];rfl
end R5Z.Cantor.Queries.LiftRun.Deep
