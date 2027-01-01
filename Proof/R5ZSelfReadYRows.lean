import R5ZFullReadY
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 16000
namespace R5ZSelfReadY
open OmegaY.Normalization.Scale Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5ZZoneYRun
open R5Z.Fee.Pieces.Forest.Relative.Cert (Grid Cell test bit weightCheck verified digits inside symbol)
open R5ZFullReadY
open R5ZYLiftPosition (stem extra)

def w : List ℕ := [4,9,24,38,79]
def h3 := (extra 2).tip 3 0
def h5 := (extra 2).tip 5 0

def five : List Row := [(ground,4),(secondRow,3),(publicRow,3),(h3,3),(extra 2,3),(stem 3,3)]
def six : List Row := [(ground,5),(secondRow,5),(publicRow,5),(h3,5),(h5,5),
  (extra 2,5),(stem 3,5),(stem 5,5)]
def ledger : Book := [headRows,lastRows true,five,six]

/-- 本例的全部格。保留每一实际要求的所有父，尚未筛选最晚付款父。 -/
def grid : Grid := fun j =>
  let tail := R5ZYLiftPosition.fixedTail 2
  let c := headRows ++ tail
  let e := ((ground,4) :: lastRows false) ++ c
  ([[],[(ground,0)],tail,c,lastRows true ++ c,e,six ++ e][j]?).getD []

def weight (p : Pieces.Forest.Relative.Cert.Cell) : ℕ :=
  if p.2 < 4 then R5ZYLiftPosition.fee 2 p else
  if p.2 = 4 then 15 else
  if p.1 = ground then 14 else if p.1 = secondRow then 9 else
  if p.1 = publicRow then 6 else if p.1 < extra 2 then 4 else if p.1 = extra 2 then 2 else 1

theorem checked : ∃ s : Expr, s.val = fullHead w ∧ (code s).bit = bit grid ∧ Local (code s) 2 := by
  have v : ∀ j, test grid 7 j := by
    intro j
    by_cases h : j < 7
    · have a : (List.range 7).all (test grid 7) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have b : grid j = [] := by
      unfold grid;dsimp only;rw [List.getElem?_eq_none (by change 7 ≤ j;omega)];rfl
    simp [Pieces.Forest.Relative.Cert.test,Pieces.Forest.Relative.Cert.domTest,b]
  have a : ∀ j ∈ List.range 7, weightCheck grid weight j = true ∧ (grid j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 7, (symbol grid j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,inside b l o (by simpa using k) (by decide +kernel)⟩
  rw [digits b ((code_n _).symm.trans l) (W:=weight) (by simpa using a) rfl]
  decide +kernel

theorem real : treeHead w = w ∧ supportLeaves w = [] ∧ R5ZHeadWF.yFace.Fin w ∧
    R5ZStableY.stable w = true := by
  obtain ⟨s,e,_,l⟩ := checked
  exact R5ZYLiftPosition.stable_head (d:=w)
    ⟨⟨⟨[9,24,38,79],rfl,by decide⟩,s,e,l⟩,[9,24,38,79],rfl,by intro x m;simp at m;omega⟩
    (by unfold R5ZYLiftPosition.Spaced;decide) ⟨[38,79],rfl⟩

theorem events : book (fullHead w) = ledger := by
  obtain ⟨s,e,b,_⟩ := checked
  have t (i : ℕ) : eventsAt (fullHead w) i = emit (grid i) := by
    rw [←e,actual_rows];symm;apply emit_eq;intro h j;rw [b];rfl
  change [eventsAt _ 3, eventsAt _ 4, eventsAt _ 5, eventsAt _ 6] = _
  rw [t,t,t,t];decide +kernel

theorem addresses : StrongRun.rows (CrownThin.input (fullHead w)) =
    [[],[some ground],[some ground,some secondRow],
      [some ground,some secondRow,some (extra 2)],
      [some ground,some secondRow,some (extra 2),some (extra 3)],
      [some ground,some secondRow,some (extra 2),some (stem 3),some ground],
      [some ground,some secondRow,some (extra 2),some (stem 3),some ground,some (stem 5)]] := by
  obtain ⟨s,e,b,_⟩ := checked
  have r : Records (code s) ⟨7,grid⟩ := by
    refine ⟨by rw [code_n];unfold len;rw [e];rfl,?_⟩;intro i _ h j;rw [b];rfl
  rw [←e];change StrongRun.rows (quickInput s) = _;rw [R5ZYLiftPosition.row_unique (quickInput_ok s) r];decide +kernel
end R5ZSelfReadY
