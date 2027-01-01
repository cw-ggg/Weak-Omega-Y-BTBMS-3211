import R5ZSelfWriteYRun
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZSelfWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit strict)
open R5ZFullWriteY
open OmegaY.Normalization.Scale Table
open R5ZFullWriteY.Reduced (D I)
open R5ZFullRealY (lo hi ext K route axisAt finishD finishI granted charges)
open R5ZFullReadY (highest packFees)

def headCost := [(0,up (1,0))]
def jointCost := [(1,up (1,0)),(1,up (0,1))]
def tailCost := [(2,up (1,0)),(2,up (0,1)),(2,empty)]

def lastTree : YTree := .mk (.odd 2 tailCost []) empty
def carrier : YTree := .mk (.odd 1 jointCost [lastTree]) empty
def issuer : YTree := .mk (.odd 1 jointCost []) (.mk [carrier] [])
def forest : List YTree := [.mk (.odd 0 headCost [issuer]) empty]

/-- 从实际父号压到名次，逐父删除被后费吸收的行。 -/
theorem pack :
    packFees [2] [(2,highest 0),(2,1,0)] = some headCost ∧
    packFees [2,3] [(3,highest 0),(3,highest 1),(3,1,0),(3,0,1)] = some jointCost ∧
    packFees [2,3,5] [(5,highest 0),(5,highest 1),(5,highest 2),(5,1,0),(5,0,1),(5,0,0)] =
      some tailCost := ⟨rfl,rfl,rfl⟩

def nest (j : ℕ) (cs : List (ℕ × YPacket)) (ts : List YTree) := charged j cs (.mk ts [])

theorem nested : [nest 0 headCost [nest 1 jointCost [nest 1 jointCost [nest 2 tailCost []]]]] = forest := rfl

def path0 := route 0 []
def path1 := route 1 path0
def path2 := path1 ++ [(5,(finishI 1).axis)]
def tailCharges : Charges := [toLex (2,D),toLex (2,I),toLex (2,unit)]

theorem read_costs : headCost.mapM readCost = some (charges 0 D) ∧
    jointCost.mapM readCost = some (charges 1 I) ∧ tailCost.mapM readCost = some tailCharges :=
  ⟨rfl,rfl,rfl⟩

def visible := [entry 4 ground,entry 3 (lo 1)]
def finalRow := [entry 5 (bare 5 0)]
def trace := [own 0,own 1,visible,finalRow]

def terminal : Allocation :=
  let rows := ({} : Axis).rows ++ [(lo 0,[K 0]),(ext 0 1,[K 1]),((hi 0).tip 5 0,[K 2]),
    (hi 0,[D]),(lo 1,[I]),(bare 5 0,[unit])]
  {axis := ⟨rows,[⟨hi 0,[K 2],K 3⟩]⟩,total := [D,I,unit],last := bare 5 0,grants := finalRow}

theorem allocations : allocate 2 path0 (charges 0 D) = some (granted 0 (finishD 0)) ∧
    allocate 3 path1 (charges 1 I) = some (granted 1 (finishI 1)) ∧
    allocate 4 path1 (charges 1 I) = some (granted 1 (finishI 1)) := ⟨rfl,rfl,rfl⟩

theorem issued : issue 3 2 1 (granted 0 (finishD 0)) [issuer] = some ⟨axisAt 1,[own 0],none⟩ ∧
    issue 4 3 2 (granted 1 (finishI 1)) [] = some ⟨(finishI 1).axis,[own 1],none⟩ ∧
    issue 5 4 2 (granted 1 (finishI 1)) [lastTree] =
      some ⟨(finishI 1).axis,[visible],some ⟨lo 1,I⟩⟩ ∧
    issue 6 5 3 terminal [] = some ⟨terminal.axis,[finalRow],none⟩ := ⟨rfl,rfl,rfl,rfl⟩

/-- 输入为单支材料每列的次行父链和跳过两锚后的原费。压名、归约后再按头号切高低。 -/
abbrev Bill := List ℕ × R5ZFullReadY.Fees

def assemble (bs : List Bill) : Option (List YTree) :=
  bs.foldrM (fun b ts => do
    guard (!b.1.isEmpty)
    let cs ← packFees b.1 b.2
    return [nest (b.1.length-1) cs ts]) []

theorem assemble_cons {p : List ℕ} {r : R5ZFullReadY.Fees} {bs : List Bill}
    {ts : List YTree} {cs : List (ℕ × YPacket)} (n : p ≠ [])
    (a : assemble bs = some ts) (k : packFees p r = some cs) :
    assemble ((p,r)::bs) = some [nest (p.length-1) cs ts] ∧
    R5ZStableScanY.join (nest (p.length-1) cs ts) = some (p.length-1,cs,.mk ts []) := by
  refine ⟨?_,(split_back _ _ _).2⟩
  unfold assemble at a ⊢
  rw [List.foldrM_cons,a];simp [k,n,guard]

def bills : List Bill :=
  let m : Bill := ([2,3],[(3,highest 0),(3,highest 1),(3,1,0),(3,0,1)])
  [([2],[(2,highest 0),(2,1,0)]),m,m,
    ([2,3,5],[(5,highest 0),(5,highest 1),(5,highest 2),(5,1,0),(5,0,1),(5,0,0)])]

theorem assembled : assemble bills = some forest := by
  have e := (assemble_cons (bs:=[]) (by decide) rfl pack.2.2).1
  have m := (assemble_cons (by decide) e pack.2.1).1
  have u := (assemble_cons (by decide) m pack.2.1).1
  exact (assemble_cons (by decide) u pack.1).1
end R5ZSelfWriteY
