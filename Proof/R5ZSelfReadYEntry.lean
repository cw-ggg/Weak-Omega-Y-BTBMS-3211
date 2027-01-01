import R5ZSelfReadYRows
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace R5ZSelfReadY
open OmegaY.Normalization.Scale Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.Fee R5ZZoneYRun R5Z.StrongRun
open R5Z.Fee.Pieces.Forest.Relative.Cert (Cell test bit weightCheck verified digits)
open R5ZYLiftPosition (fixedTail fixedPart finish stem extra row_unique)

def original := [1,3,10,11,2,5,15,24,51]
def relative := [1,2,5,15,24,51]

def sheet (cs : List Col) : Sheet := ⟨cs.length,fun j => cs[j]?.getD []⟩

theorem certified {cs : List Col} {W : Bit → ℕ} {u : List ℕ}
    (a : (List.range cs.length).all (test (sheet cs).cols cs.length))
    (k : ∀ j ∈ List.range cs.length, weightCheck (sheet cs).cols W j = true ∧ ((sheet cs).cols j).Nodup)
    (z : (sheet cs).cols 0 = [])
    (d : (List.range cs.length).map (fun x => (((sheet cs).cols x).map W).sum + 1) = u) :
    ∃ s : Expr, s.val = u ∧ Records (code s) (sheet cs) := by
  have v : ∀ j, test (sheet cs).cols cs.length j := by
    intro j
    by_cases h : j < cs.length
    · exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have e : (sheet cs).cols j = [] := by simp [sheet,List.getElem?_eq_none (by omega : cs.length ≤ j)]
    simp [Pieces.Forest.Relative.Cert.test,Pieces.Forest.Relative.Cert.domTest,e]
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,(digits b ((code_n _).symm.trans l) (W:=W) (by simpa using k) z).trans d,l.symm,?_⟩
  intro i _ h j;rw [b];rfl

def early : List Col :=
  let c := (ground,3) :: finish 1 1
  [[],fixedTail 1,fixedPart 1 ++ fixedTail 1,finish 1 2,c,
    [(ground,4),(secondRow,4),((extra 1).tip 2 0,4),((extra 1).tip 4 0,4),
      (extra 1,4),(stem 2,4)] ++ c]

def priceAt (p : Bit) : ℕ :=
  if p.2 < 3 then R5ZYLiftPosition.fee 1 p else
  if p.2 = 3 then 10 else if p.1 = ground then 9 else if p.1 = secondRow then 6 else
  if p.1 < extra 1 then 4 else if p.1 = extra 1 then 2 else 1

def capped : List Col := (List.range 6).map grid ++ [(grid 6).erase (stem 5,5)]

theorem strong : StrongRun.strong original = relative := by decide +kernel

theorem cap : LetterRun.capY relative = w := by
  obtain ⟨s,e,r⟩ := certified (cs:=early) (W:=priceAt) (u:=[1,2,5,15,24,50])
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  have a : rows (source relative) = rows (sheet early) := by
    rw [source,show changeLast Nat.pred relative = [1,2,5,15,24,50] from rfl,←e]
    exact row_unique (quickInput_ok s) r
  have b : LetterRun.capTable (rows (sheet early)) = rows (sheet capped) := by decide +kernel
  obtain ⟨t,f,v⟩ := certified (cs:=capped) (W:=weight) (u:=[1,2,4,9,24,38,78])
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  rw [LetterRun.capY,a,b,LetterRun.decode_rows v,f];rfl

theorem entry : LetterRun.entry original = [w] := by
  rw [LetterRun.entry,strong,LetterRun.letters]
  change [LetterRun.capY relative] = _
  rw [cap]
end R5ZSelfReadY
