import R5ZFrontCallEntryGap
import R5ZFrontBoundGap
import R5ZFrontBoundHigh
import R5ZFrontBoundCalls

/-! 共同恢复与实际普通侧的正、反两次读取。 -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4600000
namespace R5ZFrontCallEntry
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open R5ZFrontBound (Inside Fresh Root)
open R5ZTipStruct (Tip Tree Packet fresh collect)
open R5ZTipDepth (Port backward inner sourceB)
open R5ZFrontBook (ReadPacket ReadTree Reads Physical regular)
open R5ZTipOrder (All)
open Weak (Word)
open BTBMS (Forest)

/-- 包括非稳定压头中的树内头和高叶。恢复时保留母头旧项。 -/
theorem Prior.insideY {p : Port Word} {h x : Word} {b w f}
    (a : Prior (R5ZFrontBook.weak p) yFace h x) (v : yFace.Fin h) (s : yRun.stable h = true)
    (e : yRun.raise x = some (b,w)) (r : Fresh yFace (b.old ++ yFace.q.support h) f) :
    Inside yRun yFace b w f h := (R5ZFrontBound.callsY a.fin v s e r).mp a.lt

theorem Prior.insideB {q : Port Forest} {h x : Forest} {b w f}
    (a : Prior (regular q) bFace h x) (v : bFace.Fin h) (s : bRun.stable h = true)
    (e : bRun.raise x = some (b,w)) (r : Fresh bFace (b.old ++ bFace.q.support h) f) :
    Inside bRun bFace b w f h := (R5ZFrontBound.callsB a.fin v s e r).mp a.lt

namespace Checks
open R5ZTipDescent.Gap (u uc)
open R5ZRaiseDescBT.Example (spare)
open R5ZRaisedBT.Test (target innerKid)
abbrev first := R5ZRaisedBT.Test.first
open R5ZFrontBound.High (book finite)
open R5ZTipCompress.BT (frame)
open R5ZStableScanY (two)

theorem duplicate : let d := R5ZTipDescent.plain yFace u
    ∃ x, yFace.Fin x ∧ yRun.stable x = false ∧ yRun.raise x = some (d,[uc,uc]) ∧
      (∀ z, yRun.Calls d [uc,uc] z → z < u) ∧ u < x ∧
      ∀ f, Fresh yFace (d.old ++ yFace.q.support u) f → ¬ Root yRun yFace d [uc,uc] f u := by
  obtain ⟨v,s,x,t,k,r,g,l⟩ := R5ZFrontBound.counterexample
  exact ⟨x,t,k,r,g,l,fun _ p j => l.not_gt ((R5ZFrontBound.iffY t v s r p).mpr j)⟩

def tree (x : Forest) : Tree Forest := .mk (.even two (frame.body x) []) (.mk [] (Codec.forests.tag 1))
def port (x : Forest) : Port Forest :=
  ⟨fun _ => some [tree x],fun _ => none,Tip.k,0,fun _ _ => 2⟩

theorem reads {x : Forest} (v : bFace.real x) (e : frame.values x = []) :
    Reads (regular (port x)) spare [tree x] := by
  have fr : R5ZTipExtend.Frames (regular (port x)) bFace := R5ZTipExtend.regular_frames _ _ _
  have t : R5ZTipTails.Tail B (Codec.forests.tag 1) := by
    apply (R5ZTipTails.batch_domain _ (fr.native spare finite.1)).mpr
    · rw [fr.support,fr.codec];exact finite.2
    · change Codec.forests.tag 1 ∈ frame.values spare
      rw [show frame.values spare = [Codec.forests.tag 1] by decide +kernel];exact .head _
    exact Codec.forest_ready
  refine ⟨List.forall_mem_singleton.mpr (.mk (.even ⟨⟨x,fr.valid _ v,rfl,congrArg List.length e⟩,
    by simp [All],by simp,by simp⟩ (by simp [collect])) (.mk (by simp) t)),?_⟩
  rw [show [tree x].flatMap (Tree.support (regular (port x)).code.leaves) = [1] by
    simp [tree,Tree.support,Packet.support,Tip.support];rfl]
  exact List.Subset.refl _

theorem stable : bRun.stable spare = true := R5ZFrontBound.High.counterexample.2.1

theorem firstEntry (p : Port Word) :
    Reads (regular (port first)) spare [tree first] ∧
    inner (backward (port first) p) spare = [first] ∧ Prior (regular (port first)) bFace spare first := by
  have cut : R5ZTipDescent.Cut first.cols spare.cols := ⟨by decide,by decide,by decide⟩
  have r := reads (R5ZTipDescent.prefixB finite.1 cut).1 rfl
  have o : Origins (regular (port first)) Tip.k spare [tree first] (originB spare) := by
    have t := r.1 (tree first) (.head _)
    cases t with
    | mk _ b =>
      cases b with
      | mk _ g =>
        refine List.forall_mem_singleton.mpr (.mk (.even ?_ (by simp [collect])) (.mk (by simp) g))
        intro x as e
        change some (first,[]) = some (x,as) at e
        cases e
        exact ⟨fun _ i => False.elim (List.not_mem_nil i),.here (.cut cut)⟩
  have i : inner (backward (port first) p) spare = [first] := rfl
  exact ⟨r,i,priorB finite stable (p:=p) (by rfl : (port first).read spare = some [tree first]) r o _
    (by rw [i];exact .head _)⟩

/-- 母头保留 1 号，压头本身没有旧号。只还原压头的旧号会误判。 -/
theorem rejected (p : Port Word) :
    Reads (regular (port innerKid)) spare [tree innerKid] ∧
    inner (backward (port innerKid) p) spare = [innerKid] ∧
    bFace.Fin innerKid ∧ bRun.stable innerKid = false ∧ bRun.raise innerKid = some (book,[target]) ∧
    (∀ h, bRun.Calls book [target] h → h < spare) ∧
    Fresh bFace book.old id ∧ Root bRun bFace book [target] id spare ∧ spare < innerKid ∧
    (∀ f, Fresh bFace (book.old ++ bFace.q.support spare) f → ¬ Root bRun bFace book [target] f spare) ∧
    ¬ Origins (regular (port innerKid)) Tip.k spare [tree innerKid] (originB spare) := by
  obtain ⟨_,_,v,t,e,b,l⟩ := R5ZFrontBound.High.counterexample
  obtain ⟨s,n,_⟩ := R5ZFrontBound.High.collision
  have r := reads v.1 rfl
  have i : inner (backward (port innerKid) p) spare = [innerKid] := rfl
  refine ⟨r,i,v,t,e,b,s,n,l,fun _ f k => l.not_gt ((R5ZFrontBound.iffB v finite stable e f).mpr k),?_⟩
  intro o
  exact l.not_gt (entryB finite stable (by rfl : (port innerKid).read spare = some [tree innerKid])
    r o p innerKid (by rw [i];exact .head _)).2

open R5ZFrontBook.Checks (shallow nilTail)
open R5ZStableScanY (sample branch empty evenTree ordinary test_head)
open R5ZFrontBook (weak)
open R5ZTipDepth (sourceY forward)

/-- 已有的物理读口。用其实际奇根下的偶标和空压片，取到一次成功回调。 -/
theorem physical (q : Port Forest) :
    shallow.read sample = some [branch] ∧ Reads (weak shallow) sample [branch] ∧
    Origins (weak shallow) shallow.key sample [branch] (originY sample) ∧
    R5ZTipDescent.Entry yFace (forward shallow q) sample ∧
    inner (forward shallow q) sample = [[4]] ∧
    R5ZTipStruct.resolveTrees (sourceY shallow) (sourceB q) (Frontier.callback yRun bRun (forward shallow q))
      sample 4 [branch] = some ([([4],R5ZRenameBT.least)],[R5ZStableScanY.ordinary]) := by
  obtain ⟨e,z⟩ := R5ZFrontBook.Checks.physical q
  have r := R5ZFrontBook.Checks.reads
  let E := Source (weak shallow) shallow.key (width (weak shallow) sample) (originY sample)
  have b : ReadPacket (weak shallow) E empty := .mk (by simp) nilTail
  have g : ReadTree (weak shallow) E evenTree := by
    refine .mk (.even ?_ (by simp [collect])) b
    intro x as j
    change some ([4],[]) = some (x,as) at j
    cases j
    exact ⟨fun _ i => False.elim (List.not_mem_nil i),.here (.cut ⟨by decide,by decide,by decide⟩)⟩
  have o : Origins (weak shallow) shallow.key sample [branch] (originY sample) :=
    List.forall_mem_singleton.mpr (.mk (.odd (List.forall_mem_singleton.mpr b)
      (List.forall_mem_singleton.mpr g)) b)
  refine ⟨e,r,o,entryY test_head.1 test_head.2 e r o q,?_,z⟩
  rw [inner,show (forward shallow q).read sample = _ from e];rfl
end Checks
end R5ZFrontCallEntry
