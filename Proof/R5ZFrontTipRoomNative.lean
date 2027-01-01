import R5ZFrontTipRoomTrace
import R5ZCantorLiftFrontierBooks
import R5ZCantorLiftFrontierSegments

/-! 原生端口。只在两个给定实物表示上要求各自同侧的首差判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open R5ZFrontBound (Cut)
open R5ZTipOrder (Book Same forestLT All Valid weak regular ordinary)
open R5ZTipStruct (Scope Tree Tip fresh)
open R5ZTipDepth (Machine limit Port forward backward)
open R5ZTipExtend (Frames weak_frames regular_frames)
open Frontier (Trace First Paired Cross Assemble LocalStep Trees)
open Weak (Word)
open BTBMS (Forest)
variable {P : Machine Word Forest} {Q : Machine Forest Word}
    {U : Word → Prop} {V : Forest → Prop} {x u : Word} {y v : Forest}
    {l t : Trees Word} {r s : Trees Forest}
    {xs : List (Tip Word)} {ys : List (Tip Forest)}
    {p : Port Word} {q : Port Forest}
    {i : All (Valid R5ZTipOrder.Y.weak).tip xs} {j : All (Valid ordinary).tip ys}

/-- 两侧都用作来源时各自核有限池内的键序。取不同深度。 -/
theorem ports (a : Keys (weak xs i p.depth) p.key) (b : Keys (regular ys j q.depth) q.key)
    {c : Scope Word} {d : Scope Forest}
    (src : All c.tree l) (dst : All d.tree s)
    (g : Bounds (weak xs i p.depth) (regular ys j q.depth) (limit yRun bRun (forward p q)) c
      (fresh ((R5ZTipDepth.sourceY p).headLeaves x)))
    (e : Bounds (regular ys j q.depth) (weak xs i p.depth) (limit bRun yRun (backward q p)) d
      (fresh ((R5ZTipDepth.sourceB q).headLeaves y))) :
    Fits (weak xs i p.depth) (regular ys j q.depth) yRun bRun (forward p q) x l ∧
    Fits (regular ys j q.depth) (weak xs i p.depth) bRun yRun (backward q p) y s :=
  ⟨⟨rfl,rfl,⟨p.key,q.key,rfl,rfl,a,b.separate⟩,c,src,g⟩,
    ⟨rfl,rfl,⟨q.key,p.key,rfl,rfl,b,a.separate⟩,d,dst,e⟩⟩

/-- 只含两张比较书与两侧分别读取原生顺序的事实。 -/
def Views (P : Machine Word Forest) (Q : Machine Forest Word) (x u : Word) (v y : Forest)
    (l t : Trees Word) (r s : Trees Forest) :=
  ∃ (A : Book Word) (B : Book Forest), A.N = Y ∧ B.N = R5Z.Cantor.B ∧
    Frames A yFace ∧ Frames B bFace ∧ Fits A B yRun bRun P x l ∧ Fits B A bRun yRun Q y s ∧
    Same (· < ·) (forestLT A.side) x u l t ∧ Same (· < ·) (forestLT B.side) v y r s

/-- 配对只在严格界内。交叉比较不使用两枚新候选的反读。 -/
theorem native (a : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (k : First (bRun.Level bFace 0) V y)
    (ex : R5ZTipDescent.Entry yFace P x) (ey : R5ZTipDescent.Entry bFace Q y)
    (tx : Trace yRun bRun P x v l r) (ty : Trace bRun yRun Q y u s t)
    (views : Views P Q x u v y l t r s) : Same (· < ·) (· < ·) x u v y := by
  obtain ⟨A,B,na,nb,fa,fb,fx,fy,src,dst⟩ := views
  have c : Cut yRun yFace U (some x) := h
  have d : Cut bRun bFace V (some y) := k
  obtain ⟨pair,_,_,nat,back⟩ := R5ZFrontLevel.native a c d (Frontier.testsY c d) (Frontier.testsB c d)
  rw [← na,← nb] at nat back
  have g := mixed fa fb pair nat back (first h) (first k) ex ey tx ty fx fy
  exact ⟨src.1.trans (g.1.trans dst.1.symm),src.2.trans (g.2.trans dst.2.symm)⟩

/-- 代替 CompareBoth 的混向接口。旧头同向比较仍用 earlier。 -/
theorem cross (a : Assemble yRun bRun yFace bFace P Q) (b : Assemble bRun yRun bFace yFace Q P)
    (views : ∀ U V, Paired yRun bRun yFace bFace P Q U V →
      ∀ x, First (yRun.Level yFace 0) U x → ∀ y, First (bRun.Level bFace 0) V y →
      ∀ u v l r s t, LocalStep yRun bRun yFace bFace P U V x v l r →
        LocalStep bRun yRun bFace yFace Q V U y u s t → Views P Q x u v y l t r s) :
    Cross yRun bRun yFace bFace P Q := by
  intro U V p x h y k u v cx cy
  obtain ⟨v',l,r,tx⟩ := a U V p x h
  obtain ⟨u',s,t,ty⟩ := b V U p.flip y k
  obtain ⟨_,_,lx⟩ := cx.trace h
  obtain ⟨_,_,ly⟩ := cy.trace k
  obtain rfl := (lx.unique tx.trace).2.2
  obtain rfl := (ly.unique ty.trace).2.2
  have same := native p h k tx.enter ty.enter tx.trace ty.trace (views U V p x h y k _ _ _ _ _ _ tx ty)
  exact ⟨same.1,Frontier.swapOrder same⟩
end R5ZFrontTipRoom
