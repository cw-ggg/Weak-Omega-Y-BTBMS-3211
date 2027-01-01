import R5ZFrontAcrossNative
import R5ZFrontLandNative
import R5ZFrontLevelNative
/-! The joint-book and restored-root tests on the actual two slices. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZFrontBound (Cut J iffY iffB fresh)
open R5ZFrontAcross (sourceY sourceB localY localB)
open R5ZHeadWF (yFace bFace)
open R5ZTipDepth (Machine limit)
open Weak (Word)
open BTBMS (Forest)
variable {U : Word → Prop} {V : Forest → Prop} {h : Option Word} {k : Option Forest}
  (c : Cut yRun yFace U h) (d : Cut bRun bFace V k)
  {f : Word → Option Forest} {g : Forest → Option Word}
include c d

theorem testsY (n : ℕ) : R5ZFrontLevel.Tests yRun bRun yFace bFace Y B
    R5ZSupportBT.Supplied h k f g n := by
  intro p a _
  have i := p.1.seg
  constructor
  · intro x z hx hz _ b w b' w' sx sz _ _ e u e' u' rx rz lt
    exact R5ZFrontAcross.across (sourceY c) R5ZLiftJointBT.renameTree (localY i a) hx hz sx sz rx rz lt
  intro x hx _ b w sx _ e u rx _ y hy sy t mt st
  have j := R5ZFrontLand.levelY c d i (fun _ a => a.1) a hx.1 hx.2 sx rx hy.1 sy
  obtain ⟨r,q⟩ := fresh rulesB.model (e.old ++ bFace.q.support t)
  exact ⟨r,q,(iffB hy st.fin (level_zero.mp st).2 sy q).mp (j.1.2 t mt)⟩

theorem testsB (n : ℕ) : R5ZFrontLevel.Tests bRun yRun bFace yFace B Y
    R5ZYFirst.Native k h g f n := by
  intro p a _
  have i := p.1.seg
  constructor
  · intro x z hx hz _ b w b' w' sx sz _ _ e u e' u' rx rz lt
    exact R5ZFrontAcross.across (sourceB d) R5ZLiftJointY.renameTree (localB i a) hx hz sx sz rx rz lt
  intro x hx _ b w sx _ e u rx _ y hy sy t mt st
  have j := R5ZFrontLand.levelB d c i (fun _ a => a.1) a hx.1 hx.2 sx rx hy.1 sy
  obtain ⟨r,q⟩ := fresh rulesY.model (e.old ++ yFace.q.support t)
  exact ⟨r,q,(iffY hy st.fin (level_zero.mp st).2 sy q).mp (j.1.2 t mt)⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
