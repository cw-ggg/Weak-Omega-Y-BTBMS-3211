import R5ZFrontCallEntryGrid
import R5ZFrontTipRoomChecks

/-! 旧号 1、压紧空档与真实移槽。 -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4600000
namespace R5ZFrontCallEntry.Gap
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace)
open R5ZTipStruct (Tip Tree Packet fresh collect)
open R5ZTipDepth (Port forward inner sourceY)
open R5ZTipOrder (All)
open R5ZFrontBook (ReadPacket ReadTree Reads Physical weak)
open R5ZTipDescent.Gap (port h u hc uc forest order finite stable actual compressed zone)
open R5ZTipCompress.YSide (frame)
open R5ZStableScanY (empty two)
open R5ZTipTails (Tail)
open R5Z.Cantor.Codec (words)
open Weak (Word)
open BTBMS (Forest)

noncomputable abbrev A := weak port
abbrev old := Packet.mk [] (words.tag 1)

theorem tag : Tail A.N (words.tag 1) := by
  have fr : R5ZTipExtend.Frames A yFace := R5ZTipExtend.weak_frames _ _ _
  apply (R5ZTipTails.batch_domain A.native.ready (fr.native u finite.2.1)).mpr
  · rw [fr.support,fr.codec];exact finite.2.2
  change words.tag 1 ∈ R5ZZoneYRun.names u
  rw [show R5ZZoneYRun.names u = [words.tag 1] by decide +kernel];exact .head _

theorem oneTail : Tail A.N [1] := by
  obtain ⟨u,k⟩ := R5ZTipOrder.Y.ones 1
  have e : A.N.raw u = [1] := k
  rw [←e]
  apply (R5ZTipTails.domain Codec.words_ok u).mpr
  rw [k];exact fun _ i => nomatch i

theorem twoTrees {E : R5ZFrontBook.Rule Word} (x : E two (frame.body u) [old]) :
    All (ReadTree A E) forest := by
  have z : ReadPacket A E empty := .mk (by simp) R5ZFrontBook.Checks.nilTail
  have y : ReadTree A E (.mk (.even two (frame.body u) [old]) empty) :=
    .mk (.even x (by simp [old,collect,Packet.walk])) z
  refine List.forall_mem_cons.mpr ⟨.mk (.odd (List.forall_mem_singleton.mpr (.mk (by simp) oneTail))
    (by simp)) (.mk (by simp) tag),List.forall_mem_singleton.mpr ?_⟩
  exact .mk (.odd (List.forall_mem_singleton.mpr z) (List.forall_mem_singleton.mpr y)) z

theorem reads : Reads A h forest := by
  have fr : R5ZTipExtend.Frames A yFace := R5ZTipExtend.weak_frames _ _ _
  refine ⟨twoTrees ⟨⟨u,fr.valid _ finite.2.1,rfl,rfl⟩,List.forall_mem_singleton.mpr
    (.mk .nil (by simp) (by simp)),?_,?_⟩,?_⟩
  · simp [old,Packet.walk];exact tag
  · change Packet.mk [] ([] : Word) ∉ [Packet.mk [] (words.tag 1)]
    simp [show ([] : Word) ≠ words.tag 1 by decide +kernel]
  change forest.flatMap (Tree.support (sourceY port).leaves) ⊆ (sourceY port).headLeaves h
  rw [show forest.flatMap (Tree.support (sourceY port).leaves) = [1,1] by decide +kernel,
      show (sourceY port).headLeaves h = [1] by decide +kernel]
  simp

/-- 先在共同压紧的册上取真前缀，再同步将旧号 0 送至 1。 -/
theorem joint : originY h u := by
  obtain ⟨_,e,v,_⟩ := R5ZTipDescent.dense Heads.weak_model R5ZHeadWF.wellY finite.1
  obtain rfl := Option.some.inj (e.symm.trans order.1)
  obtain ⟨_,g,t,_⟩ := R5ZTipDescent.dense Heads.weak_model R5ZHeadWF.wellY finite.2
  obtain rfl := Option.some.inj (g.symm.trans order.2.1)
  exact .joint (v:=uc) v (by decide +kernel) (.cut ⟨by decide,by decide,by decide⟩)
    (R5ZTipExtend.on_tags Heads.weak_model.ready.toCorrect (List.forall_mem_append.mpr ⟨t.2,v.2⟩)
      (show StrictMono Nat.succ from fun _ _ i => Nat.succ_lt_succ i))
    (by decide +kernel) (by decide +kernel)

theorem origins : Origins A port.key h forest (originY h) := by
  apply twoTrees
  intro x as e
  rw [show fresh (A.code.headLeaves h) = 2 from compressed.1] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans compressed.2.1))
  exact ⟨by intro _ i;simp [collect,old,Packet.walk] at i,
    joint⟩

theorem gap (q : Port Forest) : inner (forward port q) h = [u] ∧
    yFace.dense u = some uc ∧ yFace.dense h = some hc ∧ uc < hc ∧ hc < u ∧ u < h ∧
    R5ZTipRoom.Short yFace h hc 2 u ∧ Prior A yFace h u := by
  have a := priorY finite.1 stable.1 (by rfl : port.read h = some forest) reads origins q
  obtain ⟨n,_⟩ := actual q
  have b := a u (by rw [n];exact .head _)
  have m := b.short (R5ZTipExtend.weak_frames _ _ _) finite.1 order.1
  change R5ZTipRoom.Short yFace h hc (width (weak port) h) u at m
  rw [show width (weak port) h = 2 from compressed.1] at m
  exact ⟨n,order.2.1,order.1,order.2.2.1,order.2.2.2.1,b.lt,m,b⟩

def tree : Tree Word := .mk (.even two (frame.body u) zone) empty
def test : Port Word := {port with read := fun x => if x = u then some [tree] else none}
def bumped : Word := [4,9,10,12,12,12]

theorem material : Reads (weak test) u [tree] := by
  have fr : R5ZTipExtend.Frames A yFace := R5ZTipExtend.weak_frames _ _ _
  have lo : R5ZTipOrder.Low A.side (.mk [.mk .dual empty] []) := by
    refine .mk (List.pairwise_singleton _ _) ?_ ?_
    · intro t p h;obtain ⟨_,rfl⟩ := Tree.mk.inj (List.mem_singleton.mp h)
      exact .mk .nil (by simp) (by simp)
    intro t p h;obtain ⟨_,rfl⟩ := Tree.mk.inj (List.mem_singleton.mp h)
    exact fun _ _ i => nomatch i
  refine ⟨List.forall_mem_singleton.mpr (.mk (.even ⟨⟨u,fr.valid _ finite.2.1,rfl,rfl⟩,
    List.forall_mem_singleton.mpr lo,?_,by simp [zone]⟩ ?_)
    (.mk (by simp) R5ZFrontBook.Checks.nilTail)),?_⟩
  · simp [zone,Packet.walk,Tree.walk];exact R5ZFrontBook.Checks.nilTail
  · intro t i;obtain rfl := List.mem_singleton.mp ((R5ZTipDescent.Gap.one.cover t).mpr i);exact .dual
  rw [show [tree].flatMap (Tree.support (weak test).code.leaves) = [] by decide +kernel]
  exact List.nil_subset _

theorem slots :
    (sourceY test).compressTip 0 two (frame.body u) zone = some (uc,[.dual]) ∧
    (sourceY test).compressTip 1 two (frame.body u) zone = some (u,[.dual]) ∧
    (sourceY test).compressTip 2 two (frame.body u) zone = some (bumped,[.dual]) := by
  have v (n : ℕ) (y : Word) (e : (match (sourceY test).compressTip n two (frame.body u) zone with
      | some (x,[.dual]) => decide (x = y) | _ => false) = true) :
      (sourceY test).compressTip n two (frame.body u) zone = some (y,[.dual]) := by
    split at e <;> first | contradiction | (rw [← of_decide_eq_true e];assumption)
  exact ⟨R5ZTipDescent.Gap.one.read,v 1 u (by decide +kernel),v 2 bumped (by decide +kernel)⟩

/-- 一枚双宿主，无旧尾。宽 0 的测试误放行，宽 1 碰到母头，实际宽 2 已严格越界。 -/
theorem overflow (q : Port Forest) :
    Reads (weak test) u [tree] ∧ fresh ((sourceY test).headLeaves u) = 2 ∧
    inner (forward test q) u = [bumped] ∧ yFace.Fin bumped ∧ uc < u ∧ u < bumped ∧
    ¬ R5ZTipDescent.Entry yFace (forward test q) u := by
  have e : inner (forward test q) u = [bumped] := by
    change [tree].flatMap (R5ZTipDepth.scan (sourceY test) (fresh ((sourceY test).headLeaves u)) 4).tree = _
    decide +kernel
  have f := R5ZTipDescent.changed Heads.weak_model (f:=Nat.succ) (fun _ _ i => Nat.succ_lt_succ i)
    finite.2 (y:=bumped) (by decide +kernel)
  have g : u < bumped := by decide +kernel
  exact ⟨material,by decide +kernel,e,f,by decide +kernel,g,
    fun m => g.not_gt (m bumped (by rw [e];exact .head _)).2⟩
end R5ZFrontCallEntry.Gap
