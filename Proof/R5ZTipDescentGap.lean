import R5ZTipDescentNative
import R5ZStableScanYGrid

namespace R5ZTipDescent.Gap
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5ZZoneYRun R5ZHeadWF
open R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Codec (words)
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open Forest.Relative.Cert (Grid Cell bit test verified weightCheck digits inside check single base low)
set_option maxHeartbeats 6200000
set_option maxRecDepth 24000

def h : List ℕ := [4,9,10,12,12,8,13,21,22,24,24]
def u : List ℕ := [4,9,10,12,12]
def hc : List ℕ := [4,9,10,12,8,13,21,22,24]
def uc : List ℕ := [4,9,10,12]

noncomputable section

def grid : Grid := fun j =>
  let k := low 2 ++ base
  let a := [(ground,3),(ground,2),(ground,1),(ground,0)]
  let b := (ground,4)::(single 4 0,4)::a
  let c := low 7 ++ k
  let d := [(ground,9),(ground,8),(ground,7),(ground,2),(ground,1),(ground,0)]
  let e := (ground,10)::(single 10 0,10)::d
  ([[],[(ground,0)],base,low 2 ++ [(single 2 0,2),(single 2 1,2)] ++ base,a,b,b,
    low 2 ++ [(single 2 0,2)] ++ base,c,low 8 ++ [(single 8 0,8),(single 8 1,8)] ++ c,
    d,e,e][j]?).getD []

def weight (p : Forest.Relative.Cert.Cell) : ℕ :=
  if p.1 = ground then [1,1,2,5,1,1,1,4,5,8][p.2]?.getD 1
  else if p.1 = secondRow ∧ p.2 = 7 then 2 else 1

theorem original : ∃ s : Expr, s.val = 1 :: 2 :: h ∧ Local (code s) 2 := by
  have v : ∀ j, test grid 13 j := by
    intro j
    by_cases l : j < 13
    · have a : (List.range 13).all (test grid 13) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr l)
    have e : grid j = [] := by
      unfold grid;dsimp only;rw [List.getElem?_eq_none (by change 13 ≤ j;omega)]
      rfl
    simp [Forest.Relative.Cert.test,Forest.Relative.Cert.domTest,e]
  have a : ∀ j ∈ List.range 13, weightCheck grid weight j = true ∧ (grid j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 13, (Forest.Relative.Cert.symbol grid j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,Forest.Relative.Cert.inside b l o (by simpa using k) (by decide +kernel)⟩
  rw [digits b ((code_n _).symm.trans l) (W:=weight) (by simpa using a) rfl]
  decide +kernel
end

theorem names : supportLeaves h = [words.tag 1] ∧ supportLeaves u = [words.tag 1] := by
  decide +kernel

theorem finite : yFace.Fin h ∧ yFace.Fin u := by
  obtain ⟨s,e,l⟩ := original
  have short : (Dynamics.take s 7).val = 1 :: 2 :: u := by change s.val.take 7 = _;rw [e];rfl
  refine ⟨⟨⟨⟨⟨_,rfl,by decide⟩,s,e,l⟩,_,rfl,?_⟩,?_⟩,
    ⟨⟨⟨⟨_,rfl,by decide⟩,_,short,?_⟩,_,rfl,?_⟩,?_⟩⟩
  · intro i m;simp at m;omega
  · intro z m;change z ∈ supportLeaves h at m;rw [names.1] at m;exact ⟨1,List.mem_singleton.mp m⟩
  · rw [code_take];exact R5ZYZone.trim_local l _
  · intro i m;simp at m;omega
  intro z m;change z ∈ supportLeaves u at m;rw [names.2] at m;exact ⟨1,List.mem_singleton.mp m⟩

theorem stable : yRun.stable h = true ∧ yRun.stable u = true := by decide +kernel

theorem order : yFace.dense h = some hc ∧ yFace.dense u = some uc ∧ uc < hc ∧ hc < u ∧ u < h := by
  decide +kernel

open R5ZTipStruct R5ZTipDepth R5ZTipCompress
open BTBMS (Forest)

/-- 两个外根。前一根有普通尾，后一根的高孩子含一个普通弱区。 -/
def forest : List (Tree (List ℕ)) :=
  let old := Packet.mk [] (words.tag 1)
  let nil := Packet.mk [] ([] : List ℕ)
  let tip := Tip.even ⟨2,by decide⟩ (YSide.frame.body u) [old]
  [.mk (.odd 0 [(0,.mk [] [1])] []) old,.mk (.odd 0 [(0,nil)] [.mk tip nil]) nil]

/-- 固定树的局部测试端口。没有把完整物理读树当作定理。 -/
def port : Port (List ℕ) :=
  ⟨fun x => if x = h then some forest else none,fun _ => none,Tip.k,3,fun _ _ => 4⟩

def packed := (sourceY port).compressTip 2 ⟨2,by decide⟩ (YSide.frame.body u) [.mk [] (words.tag 1)]
def opened := (sourceY port).expandTip 2 ⟨2,by decide⟩ u []

theorem compressed : fresh ((sourceY port).headLeaves h) = 2 ∧ packed = some (u,[]) ∧
    opened = some (YSide.frame.body u,[.mk [] (words.tag 1)]) := by
  refine ⟨by decide +kernel,?_,?_⟩
  · have a : (match packed with | some (x,[]) => decide (x = u) | _ => false) = true := by
      decide +kernel
    split at a <;> first | contradiction | (rw [← of_decide_eq_true a];assumption)
  have a : (match opened with
      | some (x,[.mk [] v]) => decide (x = YSide.frame.body u ∧ v = words.tag 1)
      | _ => false) = true := by decide +kernel
  split at a
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true a; assumption
  contradiction

theorem actual (q : Port Forest) : inner (forward port q) h = [u] ∧
    returns yRun (forward port q) h = [u] := by
  have g : inner (forward port q) h = [u] := by
    change forest.flatMap (R5ZTipDepth.scan (sourceY port) (fresh ((sourceY port).headLeaves h)) 4).tree = [u]
    decide +kernel
  refine ⟨g,?_⟩
  rw [R5ZTipDepth.returns,g,List.flatMap_singleton,frontier]
  change (if yRun.stable u then [u] else (children yRun (forward port q) u).flatMap (seek yRun (forward port q) (yRun.budget u))) = _
  rw [if_pos stable.2]

theorem initial (q : Port Forest) : Initial yRun yFace (forward port q) := by
  intro c _ _ z m
  by_cases e : c = h
  · subst c
    rw [(actual q).1] at m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨finite.2,order.2.2.2.2⟩
  simp [inner,forward,port,e] at m

theorem gap (q : Port Forest) : Solved yRun bRun (forward port q) yFace.Fin ∧
    u ∈ returns yRun (forward port q) h ∧ ¬u < hc ∧ uc ≤ u ∧ u < h := by
  have m : u ∈ returns yRun (forward port q) h := by rw [(actual q).2];exact List.mem_cons_self
  obtain ⟨_,e,_,l,r⟩ := descent R5ZTipDescent.weak crownY liftY Heads.weak_model wellY
    finite.1 stable.1 (initial q _ finite.1 stable.1) m
  obtain rfl := Option.some.inj (e.symm.trans order.2.1)
  exact ⟨solvedY (initial q),m,order.2.2.2.1.not_gt,l,r⟩
end R5ZTipDescent.Gap
