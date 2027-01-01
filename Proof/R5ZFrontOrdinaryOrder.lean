import R5ZFrontOrdinaryOrderFamily
import R5ZFrontOrdinaryOrderBook
import R5ZCantorLiftFrontierOpposed
import R5ZCantorLiftFrontierSilent
/-! 物理比较直接供给两种前沿接口。 -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace R5ZFrontOrdinaryOrder
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open R5ZTipOrder (All Same forestLT Book)
open R5ZTipDepth (Machine Port forward backward)
open R5ZTipDescent (Entry)
open R5ZTipExtend (Frames)
open R5ZFrontTipRoom (Fits Views)
open R5ZFrontBook (weak Reads ReadTree DistinctGrade)
open R5ZTipStruct (Tip)
open Frontier (Trace Paired Trees First Active Opposed)
open Weak (Word)
open BTBMS (Forest)
variable {x u : Word} {v y : Forest} {l t : Trees Word} {r s : Trees Forest}
    {p : Port Word} {q : Port Forest} {U : Word → Prop} {V : Forest → Prop}
    {P : Machine Word Forest} {Q : Machine Forest Word}

def Match (v y : Forest) (r s : Trees Forest) := ∃ f, Source f v r ∧ Source f y s

theorem Match.same (m : Match v y r s) : Same (· < ·) (forestLT R5ZTipOrder.ordinary) v y r s := by
  obtain ⟨_,a,b⟩ := m;exact dst a b

open R5ZTipTails (PlainTip PlainTree PlainPacket)

theorem plain (q : Port Forest) {f : Plan} (a : Source f y s) : All (PlainTree B) s := by
  obtain ⟨_,_,_,_,_,_,g,_⟩ := a
  intro t i
  have d := (free q (fun _ _ _ => False) g t i).1
  exact ReadTree.rec (motive_1:=fun u _ => PlainTip B u)
    (motive_2:=fun u _ => PlainTree B u) (motive_3:=fun u _ => PlainPacket B u)
    .dual (fun _ _ h k => .odd h k) (fun h _ _ => False.elim h)
    (fun _ _ h k => .mk h k) (fun _ h k => .mk k h) d

theorem entry {f : Plan} (a : Source f y s) (ty : Trace bRun yRun (backward q p) y u s t) :
    Entry bFace (backward q p) y := by
  have h := Frontier.Quiet.silent_of_plain (R5ZFrontBook.regular q) (weak p) rfl (plain q a) ty
  intro z i;rw [h.empty] at i;contradiction

/-- 原号名次键。普通端读书、支撑、键条件和物理序一次给出。 -/
theorem native (ka : p.key = Tip.k) (kb : q.key = Tip.k)
    (a : Paired yRun bRun yFace bFace (forward p q) (backward q p) U V)
    (i : First (yRun.Level yFace 0) U x) (j : First (bRun.Level bFace 0) V y)
    (ex : Entry yFace (forward p q) x)
    (tx : Trace yRun bRun (forward p q) x v l r) (ty : Trace bRun yRun (backward q p) y u s t)
    (rx : Reads (weak p) x l) (gx : All (ReadTree (weak p) (DistinctGrade Word)) l)
    (src : Same (· < ·) (forestLT R5ZTipOrder.Y.weak) x u l t) (m : Match v y r s) :
    Same (· < ·) (· < ·) x u v y := by
  obtain ⟨_,w,h⟩ := m
  obtain ⟨ry,gy⟩ := book q h
  exact R5ZFrontBook.nativeGrade ka kb a i j ex (entry h ty) tx ty rx ry gx gy src (dst w h)

/-- 与 Views 共用同一批账，普通侧只核比较书的 side 与两份物理列。 -/
def Input (P : Machine Word Forest) (Q : Machine Forest Word) (x u : Word) (v y : Forest)
    (l t : Trees Word) (r s : Trees Forest) :=
  ∃ (A : Book Word) (D : Book Forest), A.N = Y ∧ D.N = B ∧
    Frames A yFace ∧ Frames D bFace ∧ Fits A D yRun bRun P x l ∧ Fits D A bRun yRun Q y s ∧
    Same (· < ·) (forestLT A.side) x u l t ∧ D.side = R5ZTipOrder.ordinary ∧ Match v y r s

theorem views (g : Input P Q x u v y l t r s) : Views P Q x u v y l t r s := by
  obtain ⟨A,D,a,b,c,d,f,k,w,e,m⟩ := g
  exact ⟨A,D,a,b,c,d,f,k,w,by rw [e];exact m.same⟩

theorem opposed (h : ∀ x, Active yRun yFace U x → ∀ y, Active bRun bFace V y →
    First (yRun.Level yFace 0) U x ∨ First (bRun.Level bFace 0) V y →
    ∀ u v l r s t, Trace yRun bRun P x v l r → Trace bRun yRun Q y u s t →
      Input P Q x u v y l t r s) : Opposed P Q U V :=
  fun _ a _ b e _ _ _ _ _ _ g k => views (h _ a _ b e _ _ _ _ _ _ g k)
end R5ZFrontOrdinaryOrder
