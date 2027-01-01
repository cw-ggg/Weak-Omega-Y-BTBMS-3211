import R5ZFrontBoundNative
import R5ZStableBTTest

/-! 普通侧反例。只用一个新高叶，即使它本身早于界也必须恢复高名。 -/
namespace R5ZFrontBound.High
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF
open R5ZRaiseDescBT.Example (spare)
open R5ZRaisedBT.Test (target innerKid)
open R5ZFan (lift lift_block strong_raw doubleRoot)
open R5ZStableBT (decodeHead)
open BTBMS (Forest)
open R5PointAnchor (code child)
open R4Validity
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

abbrev start : Forest := R5ZRaisedBT.Test.first
abbrev book : Named.Books Forest Forest := ⟨[start],[]⟩

theorem decode : R5ZSupportBT.Native (decodeHead target) := by
  let t := child (child (child (child (child (R5TriProbe.node 1) 0) 1) 2) 0) 1
  refine ⟨t,enc_injective ?_⟩
  change enc (BTBMS.Tree.node [[],[(0,.node [[(1,.empty)],[(2,.empty),(2,.empty)]])]]) = code t
  simp only [enc_node,List.map_cons,List.map_nil,col,cell,enc_empty]
  unfold t
  have eq (x : R5WReselectReview.Cut) (n : ℕ) : code (child x n) = (TBMSY.BTBMS.NER.Raw.fs (code x) n).getD .nil := by rw [R5PointAnchor.fs];rfl
  simp only [eq]
  rw [R5Series.Ord.node_eq]
  decide +kernel

theorem valid : bFace.Fin target := by
  obtain ⟨x,e⟩ := decode
  have s : R5ZFan.Strong x.val.val := by rw [← e,← R5ZPaste.plain_iff];decide +kernel
  have n : doubleRoot ∉ x.val.val.cols := by rw [← e];decide +kernel
  have g : lift x.val.val = target := by rw [← e];decide +kernel
  refine ⟨⟨⟨g ▸ lift_block ((strong_raw _).mp s).1,.inr ⟨_,s,n,g.symm⟩⟩,
    by decide +kernel,by decide +kernel⟩,?_⟩
  intro z m
  have u : bFace.q.support target = [bFace.c.tag 0] := rfl
  rw [u] at m;exact ⟨0,List.mem_singleton.mp m⟩

theorem raw : bRun.raise innerKid = some (book,[target]) := by rfl

theorem real : bFace.Fin innerKid := by
  have e : bRun.raise target = some (⟨[],[bFace.c.tag 0]⟩,[target]) := rfl
  have c := rulesB.cover _ valid.1 _ _ e
  have v : bRun.Cover B R5ZSupportBT.Supplied bFace.real book [target] := by
    refine ⟨⟨.nil,by simp,by simp⟩,by simp,?_,c.supply,c.desc,c.full⟩
    intro z m
    obtain rfl := List.mem_singleton.mp m
    exact R5ZSiteMin.realB.1
  have j : JointLT bFace ⟨[],[]⟩ [] book [target] := by
    refine ⟨[],[target],rfl,Table.map_iff.mpr (.cons ?_ .nil),by simp⟩
    decide +kernel
  obtain ⟨x,vx,px⟩ := (rulesB.image _ _ v).mpr (by
    intro z m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,_,rfl,j⟩)
  have u : bRun.lower book [target] = some innerKid := by decide +kernel
  have eq := Option.some.inj ((rulesB.lower _ vx _ _ px).symm.trans u)
  subst x
  refine ⟨vx,?_⟩
  intro z m
  have h : bFace.q.support innerKid = [] := rfl
  rw [h] at m;contradiction

theorem finite : bFace.Fin spare :=
  R5ZTipDescent.changed rulesB.model (f:=Nat.succ) (fun _ _ h => Nat.succ_lt_succ h)
    valid (by decide +kernel)

theorem counterexample : bFace.Fin spare ∧ bRun.stable spare = true ∧
    bFace.Fin innerKid ∧ bRun.stable innerKid = false ∧ bRun.raise innerKid = some (book,[target]) ∧
    (∀ h, bRun.Calls book [target] h → h < spare) ∧ spare < innerKid := by
  refine ⟨finite,R5ZStableBT.Test.actual_gap.1,real,by decide +kernel,raw,?_,by decide +kernel⟩
  intro h i
  simp [Calls,(rulesB.single _ valid.1).2,Named.heads] at i
  rcases i with rfl|rfl <;> decide +kernel

/-- 没有保留右界的旧名时，局部首根测试会错误地通过。 -/
theorem collision : Fresh bFace book.old id ∧ Root bRun bFace book [target] id spare ∧
    ¬ Fresh bFace (book.old ++ bFace.q.support spare) id := by
  refine ⟨⟨strictMono_id,by simp⟩,?_,?_⟩
  · rw [Root,R5ZTipDepth.top,(rulesB.single _ valid.1).2,List.forall_mem_singleton]
    exact ⟨target,by decide +kernel,by decide +kernel⟩
  intro g
  exact Nat.not_lt_zero _ (g.above 1 (by rw [show bFace.q.support spare = [bFace.c.tag 1] by rfl];simp))
end R5ZFrontBound.High
