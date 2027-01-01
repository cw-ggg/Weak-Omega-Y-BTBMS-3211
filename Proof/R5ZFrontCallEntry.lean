import R5ZFrontCallEntryBT
import R5ZFrontCallEntryY

/-! 原号扫描入口及实际比较书。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontCallEntry
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open R5ZTipStruct (Tip Tree)
open R5ZTipDepth (Port forward backward inner limit)
open R5ZTipDescent (Entry)
open R5ZFrontBook (Reads weak regular setupY setupB)
open R5ZTipOrder (All)
open Weak (Word)
open BTBMS (Forest)

namespace Y
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.Outer R5ZFrontYReturn
open R5Z.Fee (secondRow)
open R5ZZoneYRun (HeadShape fullHead)

inductive Origin (H : Word) : Word → Prop where
  | cut {f : Word} : R5ZTipDescent.Cut f H → Origin H f
  | copied {f : Word} {s t : Expr} {d k : ℕ} : s.val = fullHead H → t.val = fullHead f → HeadShape f →
      (code s) secondRow 2 (2+d) → Ceiling (code s) (2+d) secondRow →
      len t = 3+k → len t+d ≤ len s → Rehang s t d k → Origin H f
  | packet {f : Word} {s t : Expr} {d : ℕ} : s.val = fullHead H → t.val = fullHead f →
      (code s) secondRow 2 (2+d) → Layout s t d →
      Image yRun yFace R5Z.Cantor.Y R5ZYFirst.Native f → Origin H f

theorem descend {H f : Word} (v : yFace.Fin H) (s : yRun.stable H = true) (o : Origin H f) :
    yFace.real f ∧ f < H := by
  have j := R5ZFrontGate.of_real v.1 s
  cases o with
  | cut i => exact R5ZTipDescent.prefixY v.1 i
  | copied a b h i c e l z => exact retained v.1 ⟨a,j⟩ b h i c e l z
  | packet a b i k g =>
    have u := g.real rulesY
    have w : Written _ H := ⟨a,j⟩
    exact ⟨u,(anchor_iff w i b u.1.1 k).mp (fun _ => localHead v.1 w le_rfl)⟩
end Y

abbrev originY := Located yFace R5Z.Cantor.Y (fun h => yRun.stable h = true) Y.Origin
abbrev originB := Located bFace B (fun h => bRun.stable h = true) BT.Origin
variable {p : Port Word} {q : Port Forest} {h : Word} {k : Forest}
  {l : List (Tree Word)} {r : List (Tree Forest)}

theorem priorY (v : yFace.Fin h) (s : yRun.stable h = true) (e : p.read h = some l)
    (a : Reads (weak p) h l) (g : Origins (weak p) p.key h l (originY h)) (q : Port Forest) :
    All (Prior (weak p) yFace h) (inner (forward p q) h) :=
  prior (R5ZTipExtend.weak_frames _ _ _) v s Y.descend (setupY p q).src e a g

theorem priorB (v : bFace.Fin k) (s : bRun.stable k = true) (e : q.read k = some r)
    (a : Reads (regular q) k r) (g : Origins (regular q) q.key k r (originB k)) (p : Port Word) :
    All (Prior (regular q) bFace k) (inner (backward q p) k) :=
  prior (R5ZTipExtend.regular_frames _ _ _) v s BT.descend (setupB q p).src e a g

theorem entryY (v : yFace.Fin h) (s : yRun.stable h = true) (e : p.read h = some l)
    (a : Reads (weak p) h l) (g : Origins (weak p) p.key h l (originY h)) (q : Port Forest) :
    Entry yFace (forward p q) h := entry (priorY v s e a g q)

theorem entryB (v : bFace.Fin k) (s : bRun.stable k = true) (e : q.read k = some r)
    (a : Reads (regular q) k r) (g : Origins (regular q) q.key k r (originB k)) (p : Port Word) :
    Entry bFace (backward q p) k := entry (priorB v s e a g p)

open Frontier (Trace First Paired)
open R5ZTipOrder (Same forestLT)
open R5ZFrontBook (Checked)

/-- 代入相反方向的两次成功轨迹。两个候选不要求已有实性。 -/
theorem native {U : Word → Prop} {V : Forest → Prop} {u : Word} {v : Forest}
    {m : List (Tree Word)} {n : List (Tree Forest)}
    (a : Paired yRun bRun yFace bFace (forward p q) (backward q p) U V)
    (i : First (yRun.Level yFace 0) U h) (j : First (bRun.Level bFace 0) V k)
    (tx : Trace yRun bRun (forward p q) h v l n) (ty : Trace bRun yRun (backward q p) k u r m)
    (rx : Reads (weak p) h l) (ry : Reads (regular q) k r)
    (ox : Origins (weak p) p.key h l (originY h)) (oy : Origins (regular q) q.key k r (originB k))
    (cx : Checked (weak p) (regular q) p.key q.key yRun bRun (forward p q) h l)
    (cy : Checked (regular q) (weak p) q.key p.key bRun yRun (backward q p) k r)
    (src : Same (· < ·) (forestLT R5ZTipOrder.Y.weak) h u l m)
    (dst : Same (· < ·) (forestLT R5ZTipOrder.ordinary) v k n r) : Same (· < ·) (· < ·) h u v k :=
  R5ZFrontBook.native a i j (entryY i.live.fin (level_zero.mp i.live).2 tx.read rx ox q)
    (entryB j.live.fin (level_zero.mp j.live).2 ty.read ry oy p) tx ty rx ry cx cy src dst
end R5ZFrontCallEntry
