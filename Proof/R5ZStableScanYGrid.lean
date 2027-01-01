import R5ZStableScanYCharge
import R5ZFeeRelativeGrid
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open Forest.Relative.Cert (Grid Cell bit test verified weightCheck digits inside check record)

def grid (paid : Bool) : Grid := fun i =>
  let k := Forest.Relative.Cert.low 2 ++ Forest.Relative.Cert.base
  let base := (publicRow,2)::k
  let row := (level 1,2)::base
  ([[],[(ground,0)],Forest.Relative.Cert.base,if paid then (level 2,2)::row else base,
    if paid then (ground,3)::row else Forest.Relative.Cert.low 3 ++ k][i]?).getD []

def weight (paid : Bool) (p : Forest.Relative.Cert.Cell) :=
  if p.1 = ground then [1,1,2,if paid then 6 else 4][p.2]?.getD 1 else
  if p.1 = secondRow ∧ p.2 = 3 then 2 else 1

def digitsAt (paid : Bool) := if paid then [1,2,4,10,15] else [1,2,4,8,13]

theorem checked (paid : Bool) : ∃ s : Expr, s.val = digitsAt paid ∧ (code s).bit = bit (grid paid) ∧ Local (code s) 2 := by
  have v : ∀ j, test (grid paid) 5 j := by
    intro j
    by_cases h : j < 5
    · have a : (List.range 5).all (test (grid paid) 5) := by cases paid <;> decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have b : (grid paid) j = [] := by
      unfold grid;dsimp only;rw [List.getElem?_eq_none (by change 5 ≤ j;omega)]
      rfl
    simp [Forest.Relative.Cert.test,Forest.Relative.Cert.domTest,b]
  have a : ∀ j ∈ List.range 5, weightCheck (grid paid) (weight paid) j = true ∧ ((grid paid) j).Nodup := by cases paid <;> decide +kernel
  have k : ∀ j ∈ List.range 5, (Forest.Relative.Cert.symbol (grid paid) j).Pairwise (· > ·) := by cases paid <;> decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,inside b l o (by simpa using k) (by cases paid <;> decide +kernel)⟩
  rw [digits b ((code_n _).symm.trans l) (W:=weight paid) (by simpa using a) rfl]
  cases paid <;> decide +kernel

theorem test_head : yFace.Fin [4,8,13] ∧ stable [4,8,13] = true := by
  obtain ⟨s,b,_,l⟩ := checked false
  refine ⟨⟨⟨⟨⟨[8,13],rfl,by decide⟩,s,b,l⟩,[8,13],rfl,by intro a m;simp at m;omega⟩,?_⟩,by decide +kernel⟩
  intro x m
  change x ∈ supportLeaves [4,8,13] at m
  have n : supportLeaves [4,8,13] = [] := by rfl
  rw [n] at m;contradiction
theorem paid_head : yFace.Fin [4,10,15] ∧ stable [4,10,15] = true := by
  obtain ⟨s,b,_,l⟩ := checked true
  refine ⟨⟨⟨⟨⟨[10,15],rfl,by decide⟩,s,b,l⟩,[10,15],rfl,by intro a m;simp at m;omega⟩,?_⟩,by decide +kernel⟩
  intro x m
  change x ∈ supportLeaves [4,10,15] at m
  have n : supportLeaves [4,10,15] = [] := by rfl
  rw [n] at m;contradiction
end R5ZStableScanY
