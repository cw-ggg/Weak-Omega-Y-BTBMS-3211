import R5ZTipTailsValue

/-! 原生词与森林。逐叶对照独立的严格下标读法。 -/
namespace R5ZTipTails
open R5Z.Cantor R5Z.Cantor.Queries
open R5Z.Cantor.Codec (words forests word_ready forest_ready words_ok forests_ok)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open BTBMS (Forest)
open R5Z.Roots (raw)
open R5Translator (EqualRank)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
set_option maxHeartbeats 1200000

theorem onY {s : GeneratedExpr} (h : rho s < Small.limit) :
    words.changeSmall forests (raw s) = Small.program.toOrdinary (raw s) := by
  rw [show Small.program.toOrdinary (raw s) = Direct.forward Small.leavesMap (raw s) from
    (Direct.forward_eq _ s).symm]
  apply Site.restricted (f := words.moveSmall forests) (k := Small.leavesMap.toOrdinary) words forests
  intro z m
  obtain ⟨i,rfl,_⟩ := (words_ok.safe s).mp h z m
  rw [words_ok.move_tag]
  change _ = (Small.indexY (Small.weak i)).map R5ZFan.finite
  rw [Small.readY]; rfl

/-- 普通侧的 `finiteIndex` 在每个原生 ε 叶上都与完整检查相同。 -/
theorem onB (t : Cut) :
    forests.changeSmall words t.val.val = Small.program.toWeak t.val.val := by
  rw [show Small.program.toWeak t.val.val = Direct.backward Small.leavesMap t.val.val from
    (Direct.backward_eq _ t).symm]
  apply Site.restricted (f := forests.moveSmall words) (k := Small.leavesMap.toWeak) forests words
  intro z m
  obtain ⟨b,rfl,_⟩ := B.fixed (supported (BT.read t).1 _ m).1
  change (R5ZFan.finiteIndex b.val.val).map Small.weak = (Small.indexB b.val.val).map Small.weak
  exact congrArg (Option.map Small.weak) (Small.ordinary_guard b)

theorem graphY {s : GeneratedExpr} (h : rho s < Small.limit) (z : Forest) :
    words.changeSmall forests (raw s) = some z ↔ EqualRank (raw s) z := by
  rw [onY h,Small.graph,and_iff_left ((y_score s).trans_lt h)]

theorem graphB (t : Cut) (w : Word) :
    forests.changeSmall words t.val.val = some w ↔ EqualRank w t.val.val ∧ R t < Small.limit := by
  rw [onB,← Small.program.inverse,Small.graph]
  exact and_congr_right fun e => by rw [scores e,b_score]

/-- 两个方向都实际成功时，无需再假设任何有限界。 -/
theorem both_iff (s : GeneratedExpr) (t : Cut) :
    words.changeSmall forests (raw s) = some t.val.val ∧
    forests.changeSmall words t.val.val = some (raw s) ↔ rho s = R t ∧ R t < Small.limit := by
  rw [graphB]
  constructor
  · rintro ⟨_,e,l⟩
    exact ⟨(y_score s).symm.trans ((scores e).trans (b_score t)),l⟩
  rintro ⟨e,l⟩
  have r : EqualRank (raw s) t.val.val := ⟨s,t,rfl,rfl,e⟩
  exact ⟨(graphY (e.trans_lt l) _).mpr r,r,l⟩

theorem sourceY {h : Word} (a : yFace.Fin h) :
    ∀ x ∈ R5ZZoneYRun.names h, Tail Y x :=
  (batch_domain word_ready (R5ZZoneYRun.native_names a.1.1)).mpr a.2

theorem sourceB {h : Forest} (a : bFace.Fin h) :
    ∀ x ∈ R5ZZoneBTRun.values h, Tail B x :=
  (batch_domain forest_ready (R5ZZoneBTRun.native a.1.1)).mpr a.2

/-- 原生性本身不足以保证弱侧换算正确。单独的后缀检查会把 [1,3,4] 当成第零叶。 -/
theorem outsideY :
    (∃ s : GeneratedExpr, raw s = [1,3,4] ∧ Small.limit ≤ rho s) ∧
    words.changeSmall forests [1,3,4] = some (R5ZFan.finite 0) ∧
    forests.changeSmall words (R5ZFan.finite 0) = some [1,2,4] ∧
    ¬ EqualRank [1,3,4] (R5ZFan.finite 0) := by
  obtain ⟨⟨s,r,u,l⟩,e,_,v⟩ := Small.outside
  have a : (words.read [1,3,4]).term = .atom [1,3,4] := by
    rw [← r]
    apply Normal.unique Y.identify (Direct.read s).1
    · exact Normal.leaf (by rw [show Y.score (raw s) = rho s from y_score s]; exact u)
    exact (Direct.read s).2.trans (y_score s).symm
  obtain ⟨b,k,g⟩ := Small.nativeB 0
  have m : (forests.read b.val.val).term = .atom (R5ZFan.finite 0) :=
    Normal.unique B.identify (BT.read b).1 (.leaf (fixedB 0))
      ((BT.read b).2.trans (g.trans (Small.scoreB _).symm))
  refine ⟨⟨s,r,l⟩,?_,?_,v⟩
  · rw [← k]
    apply forests_ok.apply_move (z := b) (C := words) (f := words.moveSmall forests)
    change Across _ (words.read [1,3,4]).term (forests.read b.val.val).term
    rw [a,m]
    apply Across.entry
    change (Small.finiteIndex [1,3,4]).map R5ZFan.finite = _
    rw [e,Small.actual]; rfl
  rw [← k,graphB,k,g]
  exact ⟨Small.paired 0,(Small.range (Small.epsilon _)).mp ⟨_,rfl⟩⟩

end R5ZTipTails
