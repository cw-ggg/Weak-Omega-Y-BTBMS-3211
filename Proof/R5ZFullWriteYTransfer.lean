import R5ZFullWriteYPair
import R5ZFullWriteYMass
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace R5ZFullWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY R5ZYLiftPosition R5ZTipStruct
open R5ZStableLineY (leaf unit)
open OmegaY.Normalization.Scale Table

theorem real (p : Bool) :
    let x := sourceAt p.toNat
    let w := block p.toNat
    LetterRun.entry x = [w] ∧ R5ZHeadWF.yFace.Fin w ∧ R5ZStableY.stable w = true ∧
    (R5ZFullReadY.read w).bind writeY = some w ∧
    ((R5ZFullReadY.read w).bind writeY).map (fun a => YRestore.restoreY [a]) = some x := by
  obtain ⟨e,f,h,_⟩ := R5ZFullReadY.real p
  refine ⟨e,f,h,round_pair p,?_⟩
  rw [round_pair,Option.map_some,← e,← point_word,YRestore.readback (actual_entry p).1]

theorem inverse_swap (p : Bool) (q : BTBMS.Forest → Option Y) (h : BTBMS.Forest) :
    (resolveTrees bCodec yCodec (back q) h 7 [R5ZFullReadY.target p]).bind
      (fun a => writeY a.2) = some (block p.toNat) := by
  rw [(R5ZFullReadY.swap p (fun _ => none) q).2.1 h,Option.bind_some];exact write_tree p

/-- 第二列先向 3 付 K₁(1),Δ，再向 2 付 Δ²。 -/
def turn := [(1,Packet.mk [plain [],evenTree] []),(1,up (1,0)),(0,up (2,0))]

def initial : Path := [(2,{})]

def transfer : Option Allocation := do
  let a ← allocate 2 initial [toLex (0,leaf 2 0)]
  let b ← saturated 3 2 1 a [.mk (.odd 1 turn []) empty]
  allocate 3 (initial ++ [(3,b.axis)]) (← turn.mapM readCost)

def turnTrace := do
  let a ← transfer
  let m ← a.bridge
  let t ← a.mark
  let z ← saturated 4 3 2 a []
  return (a.grants,m.low,m.owner,m.step,m.limit,t.owner,a.rest,z.columns)

theorem transfer_trace : turnTrace =
    let H := bare 2 2
    some ([entry 3 (H.tip 3 1),entry 2 H],H.tip 3 0,3,1,2,2,[toLex (0,leaf 2 0)],[[entry 3 H]]) := by
  rfl

/-- 在真正末端少付旧低位，退回旧根 2 补发，不在 3 新开。 -/
def delayed : List YTree :=
  [.mk (.odd 0 [(0,up (0,2))] [.mk (.odd 1 [(1,up (0,1))] []) empty]) empty]

theorem delayed_record : render delayed = some
    [[entry 2 (bare 2 1)],[entry 3 ground,entry 2 (bare 2 1)],
      [entry 3 (bare 2 0)],[entry 2 (bare 2 1)]] := by decide +kernel

theorem delayed_value : writeY delayed = some [4,9,14,18,9] := by
  simp only [writeY,digits_eq,delayed_record];decide +kernel

theorem implicit_value : writeY [.mk (.odd 0 [(0,up (1,0))] []) empty] =
    some [4,9,22,35,41] := by simp only [writeY,digits_eq];decide +kernel

theorem higher_pair (p : Bool) : writeY (pair 1 p) = some [4,10,34+p.toNat] ∧
    writeY (pair 2 p) = some [4,11,50+p.toNat] := by cases p <;> simp only [writeY,digits_eq] <;> decide +kernel

def transit : List YTree :=
  let low : YTree := .mk (.odd 1 turn []) empty
  let child : YTree := .mk (.odd 1 turn []) (.mk [low] [])
  [.mk (.odd 0 [(0,up (2,0))] [child]) empty]

theorem transit_record : render transit =
    let H := bare 2 2
    some [[entry 2 H],[entry 3 H],[entry 4 ground,entry 3 (H.tip 3 1),entry 2 H],
      [entry 5 H],[entry 6 ground,entry 5 (H.tip 5 1)],[entry 7 ground,entry 5 secondRow]] := by
  dsimp only;decide +kernel

set_option maxHeartbeats 12000000 in
theorem transit_value : writeY transit = some [4,10,33,55,144,231,254] := by
  simp only [writeY,digits_eq,transit_record];decide +kernel
end R5ZFullWriteY
