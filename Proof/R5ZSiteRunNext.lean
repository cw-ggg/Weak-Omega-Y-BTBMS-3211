import R5ZSiteRunProgram

/-! 族外最小头的升层词是次小字母。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
namespace R5ZSiteRun
open R5Z.Cantor R5Z.Cantor.Queries R5ZRaisedY
open LiftRun (yRun bRun toB toY step act)
open Heads (Forward Backward)
open R5ZRenameBT (least)
open BTBMS (Forest)
open Weak (Word)

def fifth : Forest := .node [R5ZFan.doubleRoot,[(1,.empty)]]

theorem next_stage : yRun.raise nextY = some (⟨[],[]⟩,[[4,5]]) ∧
    yRun.lower ⟨[],[]⟩ [[4,5]] = some nextY := by
  obtain ⟨ys,u,v,xs,a⟩ := stage next_realY
  have p : prices nextY = some [[1]] := by rfl
  obtain rfl := Option.some.inj (p.symm.trans a.price)
  have l : lifted nextY [[1]] = base [7,8] := by rfl
  obtain rfl : [7,8] = u := List.append_cancel_left (as:=anchor) (l.symm.trans a.body)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((show cut7 [7,8] = ([],[[7,8]]) from rfl).symm.trans a.cut)
  obtain ⟨ds,k,_,_,_,_,_,t⟩ := R5ZRaiseGridY.read_stage a
  have eq : ds = [[4,5]] := by
    cases k with
    | cons i j =>
      cases j
      obtain ⟨u,rfl,h⟩ := i.1
      have z := i.2.2.2.2
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show u.length = 1 by simp at z;omega)
      have g := h x (.head _)
      have d : R5Z.Letter.Double [4,5] := ⟨_,rfl,by simp⟩
      obtain ⟨⟨a,e,k⟩,r,_⟩ := R5ZRaiseImageY.raw d
      have w := r.2.2.2.2
      rw [e] at w
      obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show a.length = 1 by simp at w;omega)
      have q := k c (.head _)
      obtain rfl : x = 5 := by
        by_contra ne
        have f := r.lt i (List.Lex.cons (List.Lex.rel (by omega)))
        rw [e] at f
        have := (List.cons_lt_cons_iff.mp (List.lex_cons_iff.mp f)).resolve_right
          (fun p => List.not_lt_nil _ p.2)
        omega
      rfl
  rw [eq] at t
  obtain ⟨ds,p,_,g,_⟩ := R5ZRaiseGridY.plain next_realY rfl
  obtain rfl := (Prod.mk.inj (Option.some.inj (p.symm.trans t))).2
  exact ⟨t,g⟩

theorem next_Bstage : bRun.raise nextB = some (⟨[],[]⟩,[fifth]) ∧
    bRun.lower ⟨[],[]⟩ [fifth] = some nextB := by exact ⟨rfl,rfl⟩

theorem next_stepY (r f : Forward) (v : f [4] = some least) :
    yRun.step bRun r f nextY = some nextB := by
  have l : yRun.finite bRun f [4,5] = some fifth := by
    rw [LiftRun.finite,LiftRun.same (g:=fun _ => some least)
      (by change ∀ i ∈ [[4]], _;rw [List.forall_mem_singleton];exact v)]
    decide +kernel
  rw [step,if_neg (by decide +kernel),next_stage.1,Option.bind_some,act,LiftRun.transfer]
  simp only [List.mapM_cons,List.mapM_nil,Option.pure_def,Option.bind_eq_bind,Option.bind_some,l]
  exact next_Bstage.2

theorem next_stepB (r f : Backward) (v : f least = some [4]) :
    bRun.step yRun r f nextB = some nextY := by
  have l : bRun.finite yRun f fifth = some [4,5] := by
    rw [LiftRun.finite,LiftRun.same (g:=fun _ => some [4])
      (by change ∀ i ∈ [least], _;rw [List.forall_mem_singleton];exact v)]
    decide +kernel
  rw [step,if_neg (by decide +kernel),next_Bstage.1,Option.bind_some,act,LiftRun.transfer]
  simp only [List.mapM_cons,List.mapM_nil,Option.pure_def,Option.bind_eq_bind,Option.bind_some,l]
  exact next_stage.2

theorem next_toB (r : Forward) : toB r nextY = some nextB := by
  change yRun.step bRun r (yRun.run bRun r (yRun.budget nextY)) nextY = _
  apply next_stepY
  have t := (R5ZStableY.physical next_realY.1).2
  have h : 0 < yRun.budget nextY := by
    change 0 < R5ZStableY.rank nextY
    unfold R5ZStableY.rank;omega
  cases u : yRun.budget nextY with
  | zero => omega
  | succ i => exact LiftRun.firstY r (yRun.run bRun r i)

theorem next_toY (r : Backward) : toY r nextB = some nextY := by
  rw [LiftRun.toY_eq r next_realB];exact next_stepB _ _ (LiftRun.leastB r)

open LiftRun (ClosedHead Capped cap_source cap_graft cap_cut cap_pair)
open R5ZHeadWF (yFace bFace)
open Site

theorem plusHeads {f : Forward} {k : Backward}
    (l : ∀ n, f (y n) = some (b n)) (r : ∀ n, k (b n) = some (y n))
    (p : f nextY = some nextB) (q : k nextB = some nextY) :
    Pair weak Y (ClosedHead R5ZZoneYRun.RealHead nextY) ordinary B (ClosedHead R5ZZoneBTRun.RealHead nextB)
      (yFace.alphabet bFace f) (bFace.alphabet yFace k) := by
  have v : weak.support nextY = [] := by rfl
  have w : ordinary.support nextB = [] := by rfl
  exact cap_pair (on_runs l r) (fun _ => and_congr_right headsY) (fun _ => and_congr_right headsB)
    next_realY next_realB v w
    (LiftRun.empty_head Heads.weak_model Heads.ordinary_model next_realY next_realB v w p)
    (LiftRun.empty_head Heads.ordinary_model Heads.weak_model next_realB next_realY w v q)

def SYplus := Capped ySite R5ZYFirst.Native nextY
def SBplus := Capped bSite R5ZSupportBT.Supplied nextB

theorem plusY : SupplyCut R5ZYFirst.Native SYplus := cap_cut weak_source _
theorem plusB : SupplyCut R5ZSupportBT.Supplied SBplus := cap_cut ordinary_source _

theorem plusLetters (r : Forward) (s : Backward) :
    Pair weak Y SYplus ordinary B SBplus (Heads.letterY (toB r)) (Heads.letterB (toY s)) :=
  Site.pair (cap_source weak_source) (cap_source ordinary_source)
    (fun _ v => weak_support _ v.1) (fun _ v => ordinary_support _ v.1)
    (cap_graft ordinary_graft) weak_empty (cap_graft weak_graft) ordinary_empty
    (plusHeads (runY r) (runB s) (next_toB r) (next_toY s))

theorem through_end (r : Forward) (s : Backward) :
    Heads.fromY (toB r) endY = some endB ∧ Heads.fromBT (toB r) (toY s) endB = some endY := by
  obtain ⟨a,t,i,j,h⟩ := edge
  have u : Restricted weak Codec.words SYplus (Y.raw a) := by
    apply (restricted_iff words plusY Codec.words_ok a).mpr
    intro z f l
    have l := l.trans_eq ((Y.read a).symm.trans (congrArg Y.score i))
    apply plusY.below_eq words edge_fixed _ f l
    rw [edge_blocks,List.forall_mem_singleton]
    exact ⟨R5ZYFirst.native_iff.mpr next_realY.1,
      show ∀ m ∈ [nextY], m ≤ nextY from List.forall_mem_singleton.mpr le_rfl⟩
  obtain ⟨c,e,_,k,w⟩ := (plusLetters r s).cut_checkY plusY plusB a u
  obtain rfl : c = t := B.unique (k.symm.trans h)
  rw [← i,← j];exact ⟨e,w⟩
end R5ZSiteRun
