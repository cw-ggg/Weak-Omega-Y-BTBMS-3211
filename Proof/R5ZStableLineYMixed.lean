import R5ZStableLineYSwap
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace R5ZStableLineY.Mixed
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open Forest.Relative.Cert (Grid Cell bit test verified weightCheck digits inside check record)

def grid : Grid := fun i =>
  let k := Forest.Relative.Cert.low 2 ++ Forest.Relative.Cert.base
  let base := (publicRow,2)::k
  let row := (level 1,2)::base
  let copy := (ground,3)::row
  ([[],[(ground,0)],Forest.Relative.Cert.base,(level 2,2)::row,copy,copy,
    base, Forest.Relative.Cert.low 6 ++ k, base, Forest.Relative.Cert.low 8 ++ k][i]?).getD []

def weight (p : Forest.Relative.Cert.Cell) :=
  if p.1 = ground then [1,1,2,6,1,1,4,1,4][p.2]?.getD 1 else
  if p.1 = secondRow ∧ (p.2 = 6 ∨ p.2 = 8) then 2 else 1

def mixed : List ℕ := [4,10,15,15,8,13,8,13]

theorem checked : ∃ s : Expr, s.val = fullHead mixed ∧ (code s).bit = bit grid ∧ Local (code s) 2 := by
  have v : ∀ j, test grid 10 j := by
    intro j
    by_cases h : j < 10
    · have a : (List.range 10).all (test grid 10) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have b : grid j = [] := by
      unfold grid;dsimp only;rw [List.getElem?_eq_none (by change 10 ≤ j;omega)]
      rfl
    simp [Forest.Relative.Cert.test,Forest.Relative.Cert.domTest,b]
  have a : ∀ j ∈ List.range 10, weightCheck grid weight j = true ∧ (grid j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 10, (Forest.Relative.Cert.symbol grid j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,inside b l o (by simpa using k) (by decide +kernel)⟩
  rw [digits b ((code_n _).symm.trans l) (W:=weight) (by simpa using a) rfl]
  decide +kernel

theorem permit : yFace.Fin mixed ∧ stable mixed = true := by
  obtain ⟨s,b,_,l⟩ := checked
  refine ⟨⟨⟨⟨⟨[10,15,15,8,13,8,13],rfl,by decide⟩,s,b,l⟩,_,rfl,?_⟩,?_⟩,by decide +kernel⟩
  · intro i m;simp at m;omega
  intro x m
  change x ∈ supportLeaves mixed at m
  have n : supportLeaves mixed = [] := by rfl
  rw [n] at m;contradiction

open R5ZStableScanY
open R5Series.Figure.Affine (num)

theorem rows : symbol (fullHead mixed) 4 = copyRow 3 ∧
    symbol (fullHead mixed) 5 = copyRow 3 ∧
    symbol (fullHead mixed) 6 = [Outer.entry 2 publicRow] := by
  obtain ⟨s,b,k,_⟩ := checked
  rw [←b,symbol_eq,symbol_eq,symbol_eq,record k 4 (by decide +kernel),
    record k 5 (by decide +kernel),record k 6 (by decide +kernel)]
  decide +kernel

theorem doubles (i j : ℕ) (z : (i = 6 ∨ i = 8) ∧ (j = 2 ∨ j = i)) :
    cell (fullHead mixed) (i+1) j = some secondRow := by
  obtain ⟨s,e,k,_⟩ := checked
  rw [←e,cell_iff]
  constructor
  · rw [k,Forest.Relative.Cert.bit];rcases z with ⟨rfl|rfl,rfl|rfl⟩ <;> decide +kernel
  intro g h
  rw [k,Forest.Relative.Cert.bit] at h
  rcases z with ⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [grid,Forest.Relative.Cert.low,Forest.Relative.Cert.base] at h <;>
    rcases h with rfl|rfl <;> first | exact first_lt.le | exact le_rfl

theorem paid_run : child (fullHead mixed) 3 = some (tree 1 3) := by
  obtain ⟨a,b,c⟩ := rows
  have n : full (fullHead mixed) 3 = false := by rw [full,a,b];decide +kernel
  have k : copies (fullHead mixed) (copyRow 3) 10 4 = ([(4,5),(5,6)],6) := by
    have step (f i : ℕ) : copies (fullHead mixed) (copyRow 3) (f+1) i =
        if symbol (fullHead mixed) i = copyRow 3 then
          let p := copies (fullHead mixed) (copyRow 3) f (ystop (fullHead mixed) i)
          ((i,ystop (fullHead mixed) i)::p.1,p.2) else ([],i) := rfl
    rw [step 9 4,if_pos a,show ystop (fullHead mixed) 4 = 5 from rfl]
    simp only [step 8 5,if_pos b,show ystop (fullHead mixed) 5 = 6 from rfl,
      step 7 6,c,if_neg (by decide : [Outer.entry 2 publicRow] ≠ copyRow 3)]
  have v : outerStop (fullHead mixed) 3 = 6 := by
    rw [outerStop,if_neg (by decide +kernel),if_neg (by simp [n])]
    exact congrArg Prod.snd k
  have s : segments (fullHead mixed) 3 = [(4,5),(5,6)] := congrArg Prod.fst k
  have q : amount (fullHead mixed) 3 = some (1,3) := by
    rw [amount,simple,n,v,s];decide +kernel
  have l : R5ZStableScanY.lower (fullHead mixed) 3 = some empty := by
    rw [R5ZStableScanY.lower,v,if_pos (by rfl)]
  rw [child,q,Option.bind_eq_bind,Option.bind_some,l];rfl

theorem even_run {i : ℕ} (m : i = 6 ∨ i = 8) : child (fullHead mixed) i = some branch := by
  have b : num (fullHead mixed) i = 8 := by rcases m with rfl|rfl <;> rfl
  rw [child,amount,if_pos b,Option.bind_eq_bind,Option.bind_some,R5ZStableScanY.lower,
    if_neg (by rcases m with rfl|rfl <;> decide +kernel),if_pos ⟨b,by rcases m with rfl|rfl <;> rfl,
      by rcases m with rfl|rfl <;> decide +kernel,doubles _ _ ⟨m,.inl rfl⟩,doubles _ _ ⟨m,.inr rfl⟩⟩]
  rfl

def trees := [tree 1 3,branch,branch]

theorem run : read mixed = some trees := by
  have z : visibleRoots mixed = [3,6,8] := by
    have a : omitRoot mixed 3 = false := by
      apply Bool.eq_false_iff.mpr
      intro u
      unfold omitRoot at u
      obtain ⟨_,_,_,_,j,m,_,b,_⟩ := of_decide_eq_true u
      rw [show roots mixed = [3,6,8] from rfl] at m;simp at m;omega
    have b (x : ℕ) (m : x = 6 ∨ x = 8) : omitRoot mixed x = false := by
      have e : num (fullHead mixed) x = 8 := by rcases m with rfl|rfl <;> rfl
      rw [omitRoot];simp only [e,lt_self_iff_false,false_and,decide_false]
    rw [visibleRoots,show roots mixed = [3,6,8] from rfl]
    simp [a,b 6 (.inl rfl),b 8 (.inr rfl)]
  rw [R5ZStableScanY.read,z,List.mapM_cons,paid_run]
  simp only [Option.bind_eq_bind,Option.bind_some,List.mapM_cons,even_run (.inl rfl),even_run (.inr rfl)]
  rfl

open R5ZRenameBT (least)
open BTBMS (Forest)

theorem two_hits (r : Y → Option Forest) (q : Forest → Option Y) (n : ℕ) :
    writeY trees = some mixed ∧ (writeY trees).bind read = some trees ∧
    ∃ bs, R5ZTipStruct.resolveTrees yCodec bCodec (go r) mixed 5 trees =
        some ([([4],least),([4],least)],bs) ∧
      R5ZTipStruct.forest bCodec yCodec (back q) n 5 bs = some ([(least,[4]),(least,[4])],trees) ∧
      (R5ZTipStruct.forest bCodec yCodec (back q) n 5 bs).bind (fun z => writeY z.2) = some mixed := by
  have k := inverse permit.1 permit.2 run
  exact ⟨k,by rw [k];exact run,round_all r q n permit.1 permit.2 run⟩
end R5ZStableLineY.Mixed
