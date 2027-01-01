import R5ZSiteRunY
import R5ZSiteRunB
import R5ZCantorLiftTriple

/-! 实际递归升层。空名册的回装燃料取自输出的标签。 -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5ZSiteRun
open R5Z.Cantor R5Z.Cantor.Queries
open LiftRun (yRun bRun toB toY step act)
open Heads (Forward Backward)
open R5ZRenameBT (least)

theorem stagesY (n : ℕ) : yRun.stable (y n) = false ∧
    yRun.raise (y n) = some (⟨[],[]⟩,List.replicate n [4]) ∧
    yRun.lower ⟨[],[]⟩ (List.replicate n [4]) = some (y n) := by
  obtain ⟨_,_,h,l,p,k⟩ := upY n
  have q : R5ZRaisedY.book (y n) = ⟨[],[]⟩ := congrArg₂ Named.Books.mk h l
  rw [q] at p k
  refine ⟨?_,p,k⟩
  cases n with
  | zero => rfl
  | succ n => unfold y;rw [List.replicate_succ];rfl

theorem stagesB (n : ℕ) : bRun.stable (b n) = false ∧
    bRun.raise (b n) = some (⟨[],[]⟩,List.replicate n least) ∧
    bRun.lower ⟨[],[]⟩ (List.replicate n least) = some (b n) := by
  have p := (upB n).2.1
  have k := LiftRun.lowerB (realB n).1 p
  have q : R5ZTreeBT.book (b n) = ⟨[],[]⟩ := by
    rw [R5ZTreeBT.book,R5ZTreeBT.packets,blank,List.map_nil];rfl
  rw [q] at k
  refine ⟨?_,?_,k⟩
  · change R5ZStableBT.stable _ = _
    cases n with
    | zero => rfl
    | succ n =>
      rw [R5ZStableBT.stable,b,BTBMS.Tree.cols,List.tail_cons,List.replicate_succ]
      simp [show R5ZSiteTwo.col11 = R5ZRaisedBT.twice 1 by rfl]
  change LiftRun.upB (b n) = _
  rw [LiftRun.upB,p,Option.map_some,q]

theorem stepY (n : ℕ) (r f : Forward) (p : f [4] = some least) :
    yRun.step bRun r f (y n) = some (b n) := by
  obtain ⟨k,e,_⟩ := stagesY n
  rw [step,k,if_neg (by decide),e,Option.bind_some,act,LiftRun.transfer]
  simp only [List.mapM_nil,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    repeat_map (LiftRun.letterY p)]
  exact (stagesB n).2.2

theorem stepB (n : ℕ) (r f : Backward) (p : f least = some [4]) :
    bRun.step yRun r f (b n) = some (y n) := by
  obtain ⟨k,e,_⟩ := stagesB n
  rw [step,k,if_neg (by decide),e,Option.bind_some,act,LiftRun.transfer]
  simp only [List.mapM_nil,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    repeat_map (LiftRun.letterB p)]
  exact (stagesY n).2.2

theorem runY (r : Forward) (n : ℕ) : toB r (y n) = some (b n) := by
  change yRun.step bRun r (yRun.run bRun r (yRun.budget (y n))) (y n) = _
  apply stepY
  have t := (R5ZStableY.physical (realY n).1).2
  have h : 0 < yRun.budget (y n) := by
    change 0 < R5ZStableY.rank (y n)
    unfold R5ZStableY.rank;omega
  cases u : yRun.budget (y n) with
  | zero => omega
  | succ i => exact LiftRun.firstY r (yRun.run bRun r i)

theorem runB (r : Backward) (n : ℕ) : toY r (b n) = some (y n) := by
  rw [LiftRun.toY_eq r (realB n).1];exact stepB _ r _ (LiftRun.leastB r)

open Weak (Word)
open BTBMS (Forest)

theorem raise_iffY {h : Word} (v : R5ZZoneYRun.RealHead h) (n : ℕ) :
    yRun.raise h = some (⟨[],[]⟩,List.replicate n [4]) ↔ h = y n := by
  refine ⟨fun e => ?_,by rintro rfl;exact (stagesY n).2.1⟩
  obtain ⟨_,_,_,_,a⟩ := R5ZRaisedY.stage v
  obtain ⟨ds,_,_,_,_,_,_,k⟩ := R5ZRaiseGridY.read_stage a
  have l := (Prod.mk.inj (Option.some.inj (k.symm.trans e))).1
  obtain ⟨w,p,_,q,_⟩ := R5ZRaiseGridY.plain v (by rw [l])
  rw [l] at p q
  obtain rfl := (Prod.mk.inj (Option.some.inj (p.symm.trans e))).2
  exact Option.some.inj (q.symm.trans (stagesY n).2.2)

theorem raise_iffB {h : Forest} (v : R5ZZoneBTRun.RealHead h) (n : ℕ) :
    bRun.raise h = some (⟨[],[]⟩,List.replicate n least) ↔ h = b n := by
  refine ⟨fun e => ?_,by rintro rfl;exact (stagesB n).2.1⟩
  obtain ⟨_,_,_,_,p,_⟩ := R5ZRaiseNativeBT.run v
  have q := LiftRun.lowerB v p
  change LiftRun.upB h = _ at e
  rw [LiftRun.upB,p,Option.map_some] at e
  have k := Prod.mk.inj (Option.some.inj e)
  rw [k.1,k.2] at q
  exact Option.some.inj (q.symm.trans (stagesB n).2.2)

theorem synchronized (n : ℕ) : R5Translator.EqualRank (Small.weak n) (top (n+1)) ∧
    yRun.raise (y (n+1)) = some (⟨[],[]⟩,weak.blocks (Small.weak n)) ∧
    bRun.raise (b (n+1)) = some (⟨[],[]⟩,ordinary.blocks (top (n+1))) ∧
    yRun.lower ⟨[],[]⟩ (weak.blocks (Small.weak n)) = some (y (n+1)) ∧
    bRun.lower ⟨[],[]⟩ (ordinary.blocks (top (n+1))) = some (b (n+1)) := by
  rw [show weak.blocks (Small.weak n) = List.replicate (n+1) [4] from R5ZRenameY.tag_entry n,
    show ordinary.blocks (top (n+1)) = List.replicate (n+1) least from scan_top (n+1)]
  exact ⟨Small.paired n,(stagesY _).2.1,(stagesB _).2.1,(stagesY _).2.2,(stagesB _).2.2⟩
end R5ZSiteRun
