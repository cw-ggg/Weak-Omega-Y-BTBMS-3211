import R5ZFrontWeakOrderBook
import R5ZFrontWeakOrderFee
import R5ZCantorLiftFrontierOpposed
import R5ZFrontYReturnTable

/-! 弱侧物理头与森林之间的 Same，及前沿的两种接法。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZFrontWeakOrder
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5Z.Letter.SupportY (Input)
open R5ZZoneYRun (fullHead)
open R5ZHeadWF (yFace bFace)
open R5ZTipOrder (All Same forestLT Book)
open R5ZTipStruct (Tip)
open R5ZTipDescent (Entry)
open R5ZTipDepth (Port forward backward)
open R5ZFrontBook (Reads ReadTree DistinctGrade regular)
open R5ZStableScanY (read)
open R5ZStableLineY (writeY checkedWrite)
open Frontier (Paired Trees Trace First Active Opposed)
open OmegaY.Expansion.Dynamics (Expr)
open Weak (Word)
open BTBMS (Forest)
variable {p : Port Word} {q : Port Forest} {U : Word → Prop} {V : Forest → Prop}
  {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}
  {a b : Expr}
local notation "P" => forward p q
local notation "Q" => backward q p
local notation "W" => forestLT R5ZTipOrder.Y.weak

theorem tables (i : Input a) (e : a.val = fullHead x) (k : read x = some l)
    (j : Input b) (g : b.val = fullHead u) (h : read u = some t) :
    Same (· < ·) W x u l t := (raw i e k).same (raw j g h)

theorem candidate (i : Input a) (e : a.val = fullHead x) (k : read x = some l)
    (f : Fits t) (h : writeY t = some u) : Same (· < ·) W x u l t :=
  (raw i e k).same (printed_iff.mpr ⟨f,h⟩)

theorem checked (j : R5ZFrontYReturn.Written b u) (h : checkedWrite t = some u) : Printed u t :=
  raw j.input j.eq (R5ZStableLineY.checked_iff.mp h).2

theorem source (i : yRun.Level yFace 0 x) (k : p.read x = read x)
    (tx : Trace yRun bRun P x v l r) : Printed x l := by
  obtain ⟨f,h⟩ := i
  exact actual f h (k.symm.trans tx.read)

theorem src (i : yRun.Level yFace 0 x) (k : p.read x = read x) (g : p.write t = writeY t)
    (tx : Trace yRun bRun P x v l r) (ty : Trace bRun yRun Q y u s t) (f : Fits t) :
    Same (· < ·) W x u l t :=
  (source i k tx).same (printed_iff.mpr ⟨f,g.symm.trans ty.write⟩)

/-- 也可把右侧的 Printed 换成 checked，完全省去手工逐树检查。 -/
theorem native (ka : p.key = Tip.k) (kb : q.key = Tip.k)
    (pair : Paired yRun bRun yFace bFace P Q U V)
    (i : First (yRun.Level yFace 0) U x) (j : First (bRun.Level bFace 0) V y)
    (ex : Entry yFace P x) (ey : Entry bFace Q y)
    (tx : Trace yRun bRun P x v l r) (ty : Trace bRun yRun Q y u s t)
    (k : p.read x = read x) (w : Printed u t)
    (ry : Reads (regular q) y s) (cy : All (ReadTree (regular q) (DistinctGrade Forest)) s)
    (dst : Same (· < ·) (forestLT R5ZTipOrder.ordinary) v y r s) :
    Same (· < ·) (· < ·) x u v y := by
  have h := source i.live k tx
  obtain ⟨rx,cx⟩ := material p (printed_iff.mp h).1 x
  exact R5ZFrontBook.nativeGrade ka kb pair i j ex ey tx ty rx ry cx cy (h.same w) dst

/-- 旧头对新头及两枚新头用同一比较入口。比较书可逐对更换。 -/
theorem opposed (pair : Paired yRun bRun yFace bFace P Q U V)
    (data : ∀ x, Active yRun yFace U x → ∀ y, Active bRun bFace V y →
      First (yRun.Level yFace 0) U x ∨ First (bRun.Level bFace 0) V y →
      ∀ u v l r s t, Trace yRun bRun P x v l r → Trace bRun yRun Q y u s t →
      p.read x = read x ∧ Printed u t ∧ ∃ (A : Book Word) (B : Book Forest),
        A.N = Y ∧ B.N = R5Z.Cantor.B ∧ A.side = R5ZTipOrder.Y.weak ∧
        R5ZTipExtend.Frames A yFace ∧ R5ZTipExtend.Frames B bFace ∧
        R5ZFrontTipRoom.Fits A B yRun bRun P x l ∧ R5ZFrontTipRoom.Fits B A bRun yRun Q y s ∧
        Same (· < ·) (forestLT B.side) v y r s) : Opposed P Q U V := by
  intro x i y j h u v l r s t tx ty
  obtain ⟨k,w,A,B,e,g,z,a,b,c,d,rhs⟩ := data _ i _ j h _ _ _ _ _ _ tx ty
  exact ⟨A,B,e,g,a,b,c,d,by rw [z];exact (source (i.live pair.left) k tx).same w,rhs⟩
end R5ZFrontWeakOrder
